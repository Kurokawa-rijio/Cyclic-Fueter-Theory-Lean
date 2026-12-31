/-
  XV.13 の部品：半直線への射影で真空の期待値が N^{−1/9} で消えるときの、指数 1/9 の計算。

  設定（説明）：質量 0 の自由場の真空 |0⟩ を、右の半直線だけの真空（端は自由端）に射影する。ln x についての波数 s ごとに、
  Gauss 型の状態の指数は 2 × 2 行列（左、右）になる。u = πs として
    真空 M₀ = [[coth u, −1/sinh u], [−1/sinh u, coth u]]、射影した状態 D = diag(tanh(3u/2), tanh(u/2))。
  1. `wedge_free`・`wedge_two`：角 α のくさびの調和関数から、D と M₀ の成分（s tanh sα、s coth sα、−s/sinh sα）が出る
  2. `overlap_factor`：16 det D det M₀ / det(M₀ + D)² = 1/(1 + 3/(4 sinh²u)) = 4 sinh³u / sinh 3u
  3. `three_factor`：sinh 3u/(4 sinh³u) = (1 − e^{−6u})/(1 − e^{−2u})³
  4. `corner_integral`：∫₀^∞ ln(1 + 3/(4 sinh²u)) du = 2π²/9（ζ(2) = π²/6 から）
  5. `one_ninth`：(1/2π) ∫₀^∞ −ln(16 det D det M₀ / det(M₀ + D)²) ds = 1/9

  断り：M₀ と D は、くさびの法線微分から共通の因子 s を除いて手で置いた定義で、くさびとの対応（左の角が 3π/2 になること）は定理にしていない。
  `sinh_cube_roots` は複素数での別の書き方で、1/9 の計算には使わない。
  波数ごとの積の対数の和が ln N × (1/2π)∫ds に置き換わること（格子の極限）は、ここでは証明していない。
  重力の問題の演算子 e^{−∫(2/s)A ds} が短い距離でこの射影と同じ指数をもつことは、数値と見通しの議論で、定理ではない。
-/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CFT.CornerNinth

open Real MeasureTheory Set

/-! ### くさびの調和関数 -/

/-- 角 α の側が自由端のくさび：h(0) = 1、h″ = s²h、h′(α) = 0、−h′(0) = s tanh(sα) -/
theorem wedge_free (s α : ℝ) :
    let h : ℝ → ℝ := fun θ => cosh (s * (α - θ)) / cosh (s * α)
    let h1 : ℝ → ℝ := fun θ => -(s * sinh (s * (α - θ))) / cosh (s * α)
    h 0 = 1 ∧ (∀ θ, HasDerivAt h (h1 θ) θ) ∧ (∀ θ, HasDerivAt h1 (s ^ 2 * h θ) θ) ∧ h1 α = 0 ∧ -h1 0 = s * tanh (s * α) := by
  intro h h1
  have hc : cosh (s * α) ≠ 0 := (cosh_pos _).ne'
  have hl : ∀ θ, HasDerivAt (fun θ : ℝ => s * (α - θ)) (-s) θ := fun θ => by
    simpa using ((hasDerivAt_id θ).const_sub α).const_mul s
  refine ⟨?_, fun θ => ?_, fun θ => ?_, ?_, ?_⟩
  · simp only [h, sub_zero]; exact div_self hc
  · have := ((hl θ).cosh).div_const (cosh (s * α))
    convert this using 1
    simp only [h1]; ring
  · have := (((hl θ).sinh).const_mul s).neg.div_const (cosh (s * α))
    convert this using 1
    simp only [h]; ring
  · simp [h1]
  · simp only [h1, sub_zero, tanh_eq_sinh_div_cosh]; ring

/-- 両側の値 a, b を決めた角 π のくさび：法線微分は s(a coth πs − b/sinh πs) と s(b coth πs − a/sinh πs) -/
theorem wedge_two {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    let h : ℝ → ℝ := fun θ => (a * sinh (s * (π - θ)) + b * sinh (s * θ)) / sinh (s * π)
    let h1 : ℝ → ℝ := fun θ => (-(a * s * cosh (s * (π - θ))) + b * s * cosh (s * θ)) / sinh (s * π)
    h 0 = a ∧ h π = b ∧ (∀ θ, HasDerivAt h (h1 θ) θ) ∧ (∀ θ, HasDerivAt h1 (s ^ 2 * h θ) θ) ∧
      -h1 0 = s * (a * (cosh (s * π) / sinh (s * π)) - b * (1 / sinh (s * π))) ∧
      h1 π = s * (b * (cosh (s * π) / sinh (s * π)) - a * (1 / sinh (s * π))) := by
  intro h h1
  have hc : sinh (s * π) ≠ 0 := (sinh_pos_iff.mpr (mul_pos hs pi_pos)).ne'
  have hl : ∀ θ, HasDerivAt (fun θ : ℝ => s * (π - θ)) (-s) θ := fun θ => by
    simpa using ((hasDerivAt_id θ).const_sub π).const_mul s
  have hr : ∀ θ, HasDerivAt (fun θ : ℝ => s * θ) s θ := fun θ => by
    simpa using (hasDerivAt_id θ).const_mul s
  refine ⟨?_, ?_, fun θ => ?_, fun θ => ?_, ?_, ?_⟩
  · simp only [h, sub_zero, mul_zero, sinh_zero, add_zero]; field_simp
  · simp only [h, sub_self, mul_zero, sinh_zero, zero_add]; field_simp
  · have := ((((hl θ).sinh).const_mul a).add (((hr θ).sinh).const_mul b)).div_const (sinh (s * π))
    convert this using 1
    simp only [h1]; ring
  · have := ((((hl θ).cosh).const_mul (a * s)).neg.add (((hr θ).cosh).const_mul (b * s))).div_const (sinh (s * π))
    convert this using 1
    simp only [h]; ring
  · simp only [h1, sub_zero, mul_zero, cosh_zero]; ring
  · simp only [h1, sub_self, mul_zero, cosh_zero]; ring

/-! ### 2 × 2 の行列式と因数分解 -/

/-- 真空の行列（定義） -/
noncomputable def M0 (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh u / sinh u, -(1 / sinh u); -(1 / sinh u), cosh u / sinh u]

/-- 射影した状態の行列（定義） -/
noncomputable def D0 (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![tanh (3 * u / 2), 0; 0, tanh (u / 2)]

theorem det_M0 {u : ℝ} (hu : 0 < u) : (M0 u).det = 1 := by
  have hs : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  have h := cosh_sq u
  rw [M0, Matrix.det_fin_two_of]
  field_simp
  nlinarith [h]

theorem det_sum {u : ℝ} (hu : 0 < u) : (M0 u + D0 u).det = 2 * sinh (3 * u / 2) / (sinh u * cosh (u / 2)) := by
  have hs : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  have c1 : cosh (u / 2) ≠ 0 := (cosh_pos _).ne'
  have c3 : cosh (3 * u / 2) ≠ 0 := (cosh_pos _).ne'
  have r1 : cosh u * cosh (u / 2) + sinh u * sinh (u / 2) = cosh (3 * u / 2) := by
    rw [← cosh_add]; congr 1; ring
  have r2 : cosh (3 * u / 2) * cosh u - sinh (3 * u / 2) * sinh u = cosh (u / 2) := by
    rw [← cosh_sub]; congr 1; ring
  have e : (M0 u + D0 u).det = (cosh u / sinh u + tanh (3 * u / 2)) * (cosh u / sinh u + tanh (u / 2)) - 1 / sinh u ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [M0, D0, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, add_zero]
    ring
  rw [e, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  have e1 : cosh u / sinh u + sinh (u / 2) / cosh (u / 2) = cosh (3 * u / 2) / (sinh u * cosh (u / 2)) := by
    rw [div_add_div _ _ hs c1, r1]
  have e2 : cosh u / sinh u + sinh (3 * u / 2) / cosh (3 * u / 2)
      = (cosh (u / 2) + 2 * (sinh u * sinh (3 * u / 2))) / (sinh u * cosh (3 * u / 2)) := by
    rw [div_add_div _ _ hs c3]
    congr 1
    linear_combination r2
  rw [e1, e2]
  field_simp
  ring

/-- 行列式の比は 4 sinh³u / sinh 3u（s > 0 の実の波の組ひとつでは、正規化した重なりの 4 乗に当たる。s と −s を別々に数えれば 2 乗） -/
theorem overlap_sinh {u : ℝ} (hu : 0 < u) :
    16 * (D0 u).det * (M0 u).det / (M0 u + D0 u).det ^ 2 = 4 * sinh u ^ 3 / sinh (3 * u) := by
  have hs : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  have c1 : cosh (u / 2) ≠ 0 := (cosh_pos _).ne'
  have c3 : cosh (3 * u / 2) ≠ 0 := (cosh_pos _).ne'
  have s3 : sinh (3 * u / 2) ≠ 0 := (sinh_pos_iff.mpr (by linarith)).ne'
  have a1 : sinh u = 2 * sinh (u / 2) * cosh (u / 2) := by rw [← sinh_two_mul]; congr 1; ring
  have a3 : sinh (3 * u) = 2 * sinh (3 * u / 2) * cosh (3 * u / 2) := by rw [← sinh_two_mul]; congr 1; ring
  rw [det_M0 hu, det_sum hu, a3, D0, Matrix.det_fin_two_of, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp
  rw [show sinh u ^ 3 = sinh u ^ 2 * (2 * sinh (u / 2) * cosh (u / 2)) by rw [← a1]; ring]
  ring

/-- 因数分解：sinh 3u/(4 sinh³u) = 1 + 3/(4 sinh²u) -/
theorem three_sinh {u : ℝ} (hu : 0 < u) : sinh (3 * u) / (4 * sinh u ^ 3) = 1 + 3 / (4 * sinh u ^ 2) := by
  have hs : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  rw [sinh_three_mul]
  field_simp
  ring

theorem overlap_factor {u : ℝ} (hu : 0 < u) :
    16 * (D0 u).det * (M0 u).det / (M0 u + D0 u).det ^ 2 = (1 + 3 / (4 * sinh u ^ 2))⁻¹ := by
  rw [overlap_sinh hu, ← three_sinh hu, inv_div]

/-- 複素数での因数分解：sinh 3u = 4 sinh u · sinh(u + iπ/3) · sinh(u − iπ/3) -/
theorem sinh_cube_roots (u : ℂ) : Complex.sinh (3 * u)
    = 4 * Complex.sinh u * Complex.sinh (u + π / 3 * Complex.I) * Complex.sinh (u - π / 3 * Complex.I) := by
  have hs : Complex.sin (π / 3 : ℂ) ^ 2 = 3 / 4 := by
    have h : Real.sin (π / 3) ^ 2 = 3 / 4 := by
      rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) h
    simp only [Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat] at h2
    exact h2
  have hc : Complex.cos (π / 3 : ℂ) ^ 2 = 1 / 4 := by
    linear_combination Complex.sin_sq_add_cos_sq (π / 3 : ℂ) - hs
  have h1 := Complex.cosh_sq u
  rw [Complex.sinh_three_mul, Complex.sinh_add, Complex.sinh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I]
  linear_combination (-4 * Complex.sinh u ^ 3) * hc + (4 * Complex.sinh u * Complex.cosh u ^ 2 * Complex.I ^ 2) * hs
    + (3 * Complex.sinh u * Complex.cosh u ^ 2) * Complex.I_sq + (-3 * Complex.sinh u) * h1

/-- 指数関数での因数分解 -/
theorem three_factor {u : ℝ} (hu : 0 < u) :
    1 + 3 / (4 * sinh u ^ 2) = (1 - exp (-(6 * u))) / (1 - exp (-(2 * u))) ^ 3 := by
  have hs : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  have hE : exp (-u) ≠ 0 := (exp_pos _).ne'
  have e1 : sinh u * (2 * exp (-u)) = 1 - exp (-(2 * u)) := by
    rw [sinh_eq, show -(2 * u) = -u + -u by ring, exp_add]
    have : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
    linear_combination this
  have e3 : sinh (3 * u) * (2 * exp (-u) ^ 3) = 1 - exp (-(6 * u)) := by
    rw [sinh_eq, ← exp_nat_mul, show -(6 * u) = -(3 * u) + -(3 * u) by ring, exp_add,
      show ((3 : ℕ) : ℝ) * -u = -(3 * u) by push_cast; ring]
    have : exp (3 * u) * exp (-(3 * u)) = 1 := by rw [← exp_add]; simp
    linear_combination this
  rw [← three_sinh hu, ← e1, ← e3]
  field_simp
  ring

/-! ### 積分 -/

/-- ∫₀^∞ −ln(1 − e^{−u}) du = π²/6 -/
theorem int_base : ∫ u in Ioi (0 : ℝ), -log (1 - exp (-u)) = π ^ 2 / 6 := by
  let F : ℕ → ℝ → ℝ := fun n u => exp (-((n + 1 : ℕ) : ℝ) * u) / ((n : ℝ) + 1)
  have pos : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n => by positivity
  have hF : ∀ n, IntegrableOn (F n) (Ioi 0) := fun n => (exp_neg_integrableOn_Ioi 0 (pos n)).div_const _
  have hI : ∀ n, ∫ u in Ioi (0 : ℝ), F n u = 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 := fun n => by
    have h := integral_comp_mul_left_Ioi (fun x : ℝ => exp (-x)) 0 (pos n)
    rw [mul_zero, integral_exp_neg_Ioi_zero] at h
    simp only [F]
    rw [integral_div]
    have h' : ∫ u in Ioi (0 : ℝ), exp (-((n + 1 : ℕ) : ℝ) * u) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← mul_one (((n + 1 : ℕ) : ℝ))⁻¹, ← smul_eq_mul, ← h]
      simp only [neg_mul]
    rw [h']
    push_cast
    field_simp
    ring
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
    simpa using this
  have hn : ∀ n, ∫ u in Ioi (0 : ℝ), ‖F n u‖ = 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 := fun n => by
    rw [← hI n]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact Real.norm_of_nonneg (by simp only [F]; positivity)
  have hs := hasSum_integral_of_summable_integral_norm hF (by simp_rw [hn]; exact hz.summable)
  simp_rw [hI] at hs
  rw [hz.unique hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  have hx : |exp (-u)| < 1 := by
    rw [abs_of_pos (exp_pos _)]; exact by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  have h := hasSum_pow_div_log_of_abs_lt_one hx
  refine (h.tsum_eq.symm.trans (tsum_congr fun n => ?_))
  simp only [F]
  rw [← exp_nat_mul]
  congr 2
  ring

theorem int_scaled {a : ℝ} (ha : 0 < a) : ∫ u in Ioi (0 : ℝ), -log (1 - exp (-(a * u))) = π ^ 2 / (6 * a) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => -log (1 - exp (-x))) 0 ha
  rw [mul_zero, int_base] at h
  rw [h, smul_eq_mul]
  field_simp
  ring

theorem integrable_scaled {a : ℝ} (ha : 0 < a) : IntegrableOn (fun u : ℝ => -log (1 - exp (-(a * u)))) (Ioi 0) := by
  by_contra h
  have := int_scaled ha
  rw [integral_undef h] at this
  have : (0 : ℝ) < π ^ 2 / (6 * a) := by positivity
  linarith

/-- ∫₀^∞ ln(1 + 3/(4 sinh²u)) du = 2π²/9 -/
theorem corner_integral : ∫ u in Ioi (0 : ℝ), log (1 + 3 / (4 * sinh u ^ 2)) = 2 * π ^ 2 / 9 := by
  have e : ∀ u ∈ Ioi (0 : ℝ), log (1 + 3 / (4 * sinh u ^ 2))
      = 3 * -log (1 - exp (-(2 * u))) - -log (1 - exp (-(6 * u))) := fun u hu => by
    have hu0 : (0 : ℝ) < u := hu
    have h2 : 0 < 1 - exp (-(2 * u)) := by
      have : exp (-(2 * u)) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
      linarith
    have h6 : 0 < 1 - exp (-(6 * u)) := by
      have : exp (-(6 * u)) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
      linarith
    rw [three_factor hu0, log_div h6.ne' (pow_pos h2 3).ne', log_pow]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    integral_sub ((integrable_scaled (by norm_num : (0 : ℝ) < 2)).const_mul 3) (integrable_scaled (by norm_num : (0 : ℝ) < 6)),
    integral_mul_left, int_scaled (by norm_num : (0 : ℝ) < 2), int_scaled (by norm_num : (0 : ℝ) < 6)]
  ring

/-- 指数 1/9：波数ごとの重なりの対数を足し合わせた係数 -/
theorem one_ninth : 1 / (2 * π) * ∫ s in Ioi (0 : ℝ),
    -log (16 * (D0 (π * s)).det * (M0 (π * s)).det / (M0 (π * s) + D0 (π * s)).det ^ 2) = 1 / 9 := by
  have e : ∀ s ∈ Ioi (0 : ℝ), -log (16 * (D0 (π * s)).det * (M0 (π * s)).det / (M0 (π * s) + D0 (π * s)).det ^ 2)
      = (fun u => log (1 + 3 / (4 * sinh u ^ 2))) (π * s) := fun s hs => by
    rw [overlap_factor (mul_pos pi_pos hs), log_inv, neg_neg]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_comp_mul_left_Ioi (fun u => log (1 + 3 / (4 * sinh u ^ 2))) 0 pi_pos, mul_zero, corner_integral, smul_eq_mul]
  have := pi_ne_zero
  field_simp
  ring

end CFT.CornerNinth
