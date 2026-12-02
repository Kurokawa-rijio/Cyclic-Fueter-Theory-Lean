/-
Q3:水素原子 ― 第44段(波束上の期待値としての古典対応・第14段:
⟨r̂⟩ の等方閉形のための球座標写像の微分計算)

等方的な場合 σ₀=σ₁=σ₂=σ, a = |x₀| について、3次元ガウス波束の密度は
  (2πσ²)^(-3/2) exp(-|x-x₀|²/(2σ²)).
x₀ 方向を極軸に取り、球座標写像 Φ(r,θ,φ) = (r sinθ cosφ, r sinθ sinφ, r cosθ)
で y = x - x₀ を表すと、|y + x₀|² = r² + a² + 2ar cosθ となり、
角積分 q3_angular_integral と動径組立て q3_radial_mean_isotropic (第43段)
がそのまま入力になる。本段ではその球座標写像の微分計算を整えた:
  (i) 像のユークリッド長の二乗 ‖Φ‖² = r²、極軸方向への平行移動
      ‖Φ + a·e₂‖² = r² + a² + 2ar cosθ、
  (ii) 微分 HasFDerivAt (偏微分の行列を q3SphDeriv として明示)、
  (iii) 行列式 det = r² sinθ (r > 0, θ ∈ (0,π) では |det| = r² sinθ)、
  (iv) 開直方体 (0,∞)×(0,π)×(0,2π) 上での単射性。
正規直交枠による極軸の回転と変更変数公式の適用は次段以降。
sympy による照合 (/tmp/q3_44_sympy.py, /tmp/q3_44_num2.py):
ヤコビアン det = r² sinθ、|y + a·e_z|² の恒等式は記号差 0、
3次元積分 ∫|x|·密度 dx の直接数値照合は 2 点で閉形と一致
(σ=1, a=2 で差 3e-14; σ=2, a=1 で差 3e-7、箱の切り捨て誤差)。
フロートの桁は証明に使わず、Lean の定理が本体。
-/
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Real

namespace CFT.Q3

/-- 標準球座標写像: (r, θ, φ) ↦ (r sinθ cosφ, r sinθ sinφ, r cosθ) -/
noncomputable def q3Sph (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2),
    x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

/-- 座標射影 (Fin 3 → ℝ) →L[ℝ] ℝ -/
noncomputable abbrev q3Proj (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j

theorem q3Sph_apply_zero (x : Fin 3 → ℝ) :
    q3Sph x 0 = x 0 * Real.sin (x 1) * Real.cos (x 2) := rfl

theorem q3Sph_apply_one (x : Fin 3 → ℝ) :
    q3Sph x 1 = x 0 * Real.sin (x 1) * Real.sin (x 2) := rfl

theorem q3Sph_apply_two (x : Fin 3 → ℝ) :
    q3Sph x 2 = x 0 * Real.cos (x 1) := rfl

/-- 球座標写像の像のユークリッド長の二乗は r² -/
theorem q3Sph_norm_sq (x : Fin 3 → ℝ) :
    ∑ i, (q3Sph x i) ^ 2 = (x 0) ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [q3Sph_apply_zero, q3Sph_apply_one, q3Sph_apply_two]
  have hsc : Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 1)
  have hsc2 : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x 2)
  linear_combination (x 0) ^ 2 * Real.sin (x 1) ^ 2 * hsc2 + (x 0) ^ 2 * hsc

/-- 極軸方向に a だけずらした像のユークリッド長の二乗 -/
theorem q3Sph_add_axis_sq (x : Fin 3 → ℝ) (a : ℝ) :
    ∑ i, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2
      = (x 0) ^ 2 + a ^ 2 + 2 * a * (x 0) * Real.cos (x 1) := by
  have e0 : (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0 = q3Sph x 0 := by
    simp [Pi.add_apply, Pi.smul_apply]
  have e1 : (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 1 = q3Sph x 1 := by
    simp [Pi.add_apply, Pi.smul_apply]
  have e2 : (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 2 = q3Sph x 2 + a := by
    simp [Pi.add_apply, Pi.smul_apply]
  rw [Fin.sum_univ_three, e0, e1, e2]
  simp only [q3Sph_apply_zero, q3Sph_apply_one, q3Sph_apply_two]
  have hsc : Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 1)
  have hsc2 : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x 2)
  linear_combination (x 0) ^ 2 * Real.sin (x 1) ^ 2 * hsc2 + (x 0) ^ 2 * hsc

/-- 座標の sin の微分 -/
theorem q3Sph_hasFDerivAt_sin_coord (x : Fin 3 → ℝ) (j : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y j))
      (Real.cos (x j) • q3Proj j) x := by
  have hproj : HasFDerivAt
      (⇑(q3Proj j)) (q3Proj j) x :=
    ContinuousLinearMap.hasFDerivAt _ (x := x)
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y j))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos (x j))).comp
        (q3Proj j)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := fun y : Fin 3 → ℝ => y j) (g := Real.sin) x
      (Real.hasDerivAt_sin (x j)).hasFDerivAt hproj
  refine h.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- 座標の cos の微分 -/
theorem q3Sph_hasFDerivAt_cos_coord (x : Fin 3 → ℝ) (j : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y j))
      (-Real.sin (x j) • q3Proj j) x := by
  have hproj : HasFDerivAt
      (⇑(q3Proj j)) (q3Proj j) x :=
    ContinuousLinearMap.hasFDerivAt _ (x := x)
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y j))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin (x j))).comp
        (q3Proj j)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := fun y : Fin 3 → ℝ => y j) (g := Real.cos) x
      (Real.hasDerivAt_cos (x j)).hasFDerivAt hproj
  refine h.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- 第0成分の微分 -/
theorem q3Sph_hasFDerivAt_comp0 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => y 0 * Real.sin (y 1) * Real.cos (y 2))
      ((Real.sin (x 1) * Real.cos (x 2)) • q3Proj 0
        + (x 0 * Real.cos (x 1) * Real.cos (x 2)) • q3Proj 1
        + (-(x 0 * Real.sin (x 1) * Real.sin (x 2))) • q3Proj 2) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (q3Proj 0) x :=
    ContinuousLinearMap.hasFDerivAt (q3Proj 0) (x := x)
  have hs1 := q3Sph_hasFDerivAt_sin_coord x 1
  have hc2 := q3Sph_hasFDerivAt_cos_coord x 2
  have h := (h0.mul hs1).mul hc2
  refine h.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- 第1成分の微分 -/
theorem q3Sph_hasFDerivAt_comp1 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => y 0 * Real.sin (y 1) * Real.sin (y 2))
      ((Real.sin (x 1) * Real.sin (x 2)) • q3Proj 0
        + (x 0 * Real.cos (x 1) * Real.sin (x 2)) • q3Proj 1
        + (x 0 * Real.sin (x 1) * Real.cos (x 2)) • q3Proj 2) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (q3Proj 0) x :=
    ContinuousLinearMap.hasFDerivAt (q3Proj 0) (x := x)
  have hs1 := q3Sph_hasFDerivAt_sin_coord x 1
  have hs2 := q3Sph_hasFDerivAt_sin_coord x 2
  have h := (h0.mul hs1).mul hs2
  refine h.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- 第2成分の微分 -/
theorem q3Sph_hasFDerivAt_comp2 (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => y 0 * Real.cos (y 1))
      (Real.cos (x 1) • q3Proj 0 + (-(x 0 * Real.sin (x 1))) • q3Proj 1) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (q3Proj 0) x :=
    ContinuousLinearMap.hasFDerivAt (q3Proj 0) (x := x)
  have hc1 := q3Sph_hasFDerivAt_cos_coord x 1
  have h := h0.mul hc1
  refine h.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- 球座標写像の微分 (偏微分の行列を連続線形写像として) -/
noncomputable abbrev q3SphDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![((Real.sin (x 1) * Real.cos (x 2)) • q3Proj 0
        + (x 0 * Real.cos (x 1) * Real.cos (x 2)) • q3Proj 1
        + (-(x 0 * Real.sin (x 1) * Real.sin (x 2))) • q3Proj 2),
      ((Real.sin (x 1) * Real.sin (x 2)) • q3Proj 0
        + (x 0 * Real.cos (x 1) * Real.sin (x 2)) • q3Proj 1
        + (x 0 * Real.sin (x 1) * Real.cos (x 2)) • q3Proj 2),
      (Real.cos (x 1) • q3Proj 0
        + (-(x 0 * Real.sin (x 1))) • q3Proj 1)]

/-- 球座標写像の微分 -/
theorem q3Sph_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt q3Sph (q3SphDeriv x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact q3Sph_hasFDerivAt_comp0 x
  · exact q3Sph_hasFDerivAt_comp1 x
  · exact q3Sph_hasFDerivAt_comp2 x

/-- 球座標写像の微分の行列式は r² sinθ -/
theorem q3Sph_det_fderiv (x : Fin 3 → ℝ) :
    (fderiv ℝ q3Sph x).det = (x 0) ^ 2 * Real.sin (x 1) := by
  rw [(q3Sph_hasFDerivAt x).fderiv]
  show LinearMap.det (q3SphDeriv x).toLinearMap = (x 0) ^ 2 * Real.sin (x 1)
  rw [← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' (q3SphDeriv x).toLinearMap
      = ![![Real.sin (x 1) * Real.cos (x 2),
            x 0 * Real.cos (x 1) * Real.cos (x 2),
            -(x 0 * Real.sin (x 1) * Real.sin (x 2))],
          ![Real.sin (x 1) * Real.sin (x 2),
            x 0 * Real.cos (x 1) * Real.sin (x 2),
            x 0 * Real.sin (x 1) * Real.cos (x 2)],
          ![Real.cos (x 1), -(x 0 * Real.sin (x 1)), 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [hmat, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two]
  have hsc : Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 1)
  have hsc2 : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x 2)
  linear_combination (x 0) ^ 2 * Real.sin (x 1)
      * (Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2) * hsc
    + (x 0) ^ 2 * Real.sin (x 1) * hsc2

/-- 球座標写像の微分の行列式の絶対値 (r > 0, θ ∈ (0, π)) -/
theorem q3Sph_abs_det_fderiv (x : Fin 3 → ℝ) (h0 : 0 < x 0)
    (h1 : 0 < x 1) (h1' : x 1 < Real.pi) :
    |(fderiv ℝ q3Sph x).det| = (x 0) ^ 2 * Real.sin (x 1) := by
  rw [q3Sph_det_fderiv]
  rw [abs_of_pos (mul_pos (pow_pos h0 2) (Real.sin_pos_of_pos_of_lt_pi h1 h1'))]

/-- 球座標写像は開直方体 (0,∞)×(0,π)×(0,2π) 上で単射 -/
theorem q3Sph_injOn :
    Set.InjOn q3Sph {x : Fin 3 → ℝ |
      0 < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi} := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1, hx1', hx2, hx2'⟩ := hx
  obtain ⟨hy0, hy1, hy1', hy2, hy2'⟩ := hy
  have hr : x 0 = y 0 := by
    have hsq : (x 0) ^ 2 = (y 0) ^ 2 := by
      have h : ∑ i, (q3Sph x i) ^ 2 = ∑ i, (q3Sph y i) ^ 2 := by rw [hxy]
      rwa [q3Sph_norm_sq, q3Sph_norm_sq] at h
    have habs : |x 0| = |y 0| := (sq_eq_sq_iff_abs_eq_abs (x 0) (y 0)).mp hsq
    rwa [abs_of_pos hx0, abs_of_pos hy0] at habs
  have hθ : x 1 = y 1 := by
    have hcos : Real.cos (x 1) = Real.cos (y 1) := by
      have h2 : q3Sph x 2 = q3Sph y 2 := by rw [hxy]
      rw [q3Sph_apply_two, q3Sph_apply_two, hr] at h2
      exact mul_left_cancel₀ (ne_of_gt hy0) h2
    exact Real.injOn_cos (Set.mem_Icc.mpr ⟨hx1.le, hx1'.le⟩)
      (Set.mem_Icc.mpr ⟨hy1.le, hy1'.le⟩) hcos
  have hsin1 : Real.sin (x 1) = Real.sin (y 1) := by rw [hθ]
  have hsin1pos : 0 < Real.sin (y 1) :=
    Real.sin_pos_of_pos_of_lt_pi hy1 hy1'
  have hcosφ : Real.cos (x 2) = Real.cos (y 2) := by
    have h0 : q3Sph x 0 = q3Sph y 0 := by rw [hxy]
    rw [q3Sph_apply_zero, q3Sph_apply_zero, hr, hsin1] at h0
    exact mul_left_cancel₀ (ne_of_gt (mul_pos hy0 hsin1pos)) h0
  have hsinφ : Real.sin (x 2) = Real.sin (y 2) := by
    have h1 : q3Sph x 1 = q3Sph y 1 := by rw [hxy]
    rw [q3Sph_apply_one, q3Sph_apply_one, hr, hsin1] at h1
    exact mul_left_cancel₀ (ne_of_gt (mul_pos hy0 hsin1pos)) h1
  have hφ : x 2 = y 2 := by
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hcosφ
    rcases hk with hk | hk
    · have hk0 : k = 0 := by
        have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
        have hlt : |(2 * Real.pi) * (k : ℝ)| < 2 * Real.pi := by
          have heq : (2 * Real.pi) * (k : ℝ) = y 2 - x 2 := by
            have hkeq : (2 * (k : ℝ) * Real.pi) = y 2 - x 2 := by linarith
            linarith [hkeq]
          rw [heq, abs_lt]
          constructor <;> linarith
        rw [abs_mul, abs_of_pos h2pi] at hlt
        have hk1 : |(k : ℝ)| < 1 := by
          have h2 : (2 * Real.pi) * |(k : ℝ)| < (2 * Real.pi) * 1 := by
            rw [mul_one]; exact hlt
          exact (mul_lt_mul_left h2pi).mp h2
        have hk2 : |k| < 1 := by exact_mod_cast hk1
        exact Int.abs_lt_one_iff.mp hk2
      rw [hk0] at hk
      simp at hk
      exact hk.symm
    · have hsin2 : Real.sin (y 2) = -Real.sin (x 2) := by
        rw [hk]
        have heq : (2 * (k : ℝ) * Real.pi - x 2)
            = -(x 2 - (k : ℝ) * (2 * Real.pi)) := by ring
        rw [heq, Real.sin_neg, Real.sin_sub_int_mul_two_pi]
      have hsin0 : Real.sin (x 2) = 0 := by linarith [hsinφ, hsin2]
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hn1 : n = 1 := by
        have hb1 : (0:ℝ) < (n : ℝ) * Real.pi := by rw [hn]; exact hx2
        have hb2 : (n : ℝ) * Real.pi < 2 * Real.pi := by rw [hn]; exact hx2'
        have hc1 : (0:ℝ) < (n : ℝ) := by
          rw [mul_comm] at hb1
          exact pos_of_mul_pos_right hb1 Real.pi_pos.le
        have hc2 : (n : ℝ) < 2 := by
          have h := (mul_lt_mul_right Real.pi_pos).mp hb2
          simpa using h
        have hi1 : (0:ℤ) < n := by exact_mod_cast hc1
        have hi2 : n < 2 := by exact_mod_cast hc2
        omega
      have hx2pi : x 2 = Real.pi := by rw [← hn, hn1]; norm_num
      have hk1 : k = 1 := by
        have hy2eq : y 2 = 2 * (k : ℝ) * Real.pi - Real.pi := by rw [hk, hx2pi]
        have hb1 : (0:ℝ) < 2 * (k : ℝ) * Real.pi - Real.pi := by
          rw [← hy2eq]; exact hy2
        have hb2 : 2 * (k : ℝ) * Real.pi - Real.pi < 2 * Real.pi := by
          rw [← hy2eq]; exact hy2'
        have hc1 : (1:ℝ) / 2 < (k : ℝ) := by
          have h : (1:ℝ) * Real.pi < 2 * (k : ℝ) * Real.pi := by
            rw [one_mul]; linarith [hb1]
          have h2 : (1:ℝ) < 2 * (k : ℝ) := (mul_lt_mul_right Real.pi_pos).mp h
          linarith
        have hc2 : (k : ℝ) < 3 / 2 := by
          have h : 2 * (k : ℝ) * Real.pi < 3 * Real.pi := by linarith [hb2]
          have h2 : 2 * (k : ℝ) < 3 := (mul_lt_mul_right Real.pi_pos).mp h
          linarith
        have hi1 : (1:ℤ) < 2 * k := by
          have h1 : (1:ℝ) < 2 * (k : ℝ) := by linarith [hc1]
          exact_mod_cast h1
        have hi2 : 2 * k < 3 := by
          have h2 : (2:ℝ) * (k : ℝ) < 3 := by linarith [hc2]
          exact_mod_cast h2
        omega
      rw [hk1, Int.cast_one] at hk
      rw [hx2pi] at hk
      have hy2pi : y 2 = Real.pi := by linarith [hk]
      rw [hx2pi, hy2pi]
  funext i
  fin_cases i
  · exact hr
  · exact hθ
  · exact hφ

end CFT.Q3
