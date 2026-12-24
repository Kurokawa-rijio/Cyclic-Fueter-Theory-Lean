/-
  鍵 K5（IX.27）：規格化した 3 次元の Jüttner 分布の、非相対論の極限。

  運動量 p ∈ ℝ³、E = √(m² + |p|²)、重み E^{−j}e^{−βE}。j = 0 は運動量の測度 d³p（規格化の積分は 4πm²K₂(βm)/β）、
  j = 1 は不変測度 d³p/E に対する Jüttner の重み。規格化は重みの積分そのもので割る
  （Bessel 関数の表示は使わない）。有界な量 φ(p/√m) の平均は m → ∞ で Maxwell の平均に近づく：
    ∫φ(p/√m)E^{−j}e^{−βE}d³p / ∫E^{−j}e^{−βE}d³p → ∫φ(q)(β/2π)^{3/2}e^{−β|q|²/2}d³q。
  座標 Q = m/E では E = m/Q、|p|² = m²(1 − Q²)/Q² で、Q の平均は 1 に近づく。
  d³p/E が不変であることは、一方向のブーストで dp₁′/dp₁ = E′/E となることによる。
-/
import CFT.Quantum.MagneticChargeThermo
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace CFT.Juttner

set_option maxHeartbeats 3000000

open Real MeasureTheory Filter Topology

/-- 運動量（または速さの尺度の座標 q）の空間 ℝ³ -/
abbrev Mom : Type := EuclideanSpace ℝ (Fin 3)

/-- エネルギー E = √(m² + |p|²)（定義） -/
noncomputable def en (m : ℝ) (p : Mom) : ℝ := √(m ^ 2 + ‖p‖ ^ 2)

/-- Jüttner の重み E^{−j}e^{−βE}（定義）。j = 0 は d³p、j = 1 は d³p/E に対するもの -/
noncomputable def jw (β : ℝ) (j : ℕ) (m : ℝ) (p : Mom) : ℝ :=
  (en m p ^ j)⁻¹ * exp (-(β * en m p))

/-- 規格化した Jüttner 分布での φ(p/√m) の平均（定義） -/
noncomputable def javg (β : ℝ) (j : ℕ) (m : ℝ) (φ : Mom → ℝ) : ℝ :=
  (∫ p, φ ((√m)⁻¹ • p) * jw β j m p) / ∫ p, jw β j m p

/-- Maxwell 分布の密度 (β/2π)^{3/2}e^{−β|q|²/2}（定義） -/
noncomputable def maxw (β : ℝ) (q : Mom) : ℝ :=
  (β / (2 * π)) ^ (3 / 2 : ℝ) * exp (-(β / 2) * ‖q‖ ^ 2)

/-- s = √(1 + |q|²/m) = E/m（定義） -/
noncomputable def sf (m : ℝ) (q : Mom) : ℝ := √(1 + ‖q‖ ^ 2 / m)

/-- 尺度を変えた重み s^{−j}e^{−βm(s − 1)}（定義） -/
noncomputable def rw' (β : ℝ) (j : ℕ) (m : ℝ) (q : Mom) : ℝ :=
  (sf m q ^ j)⁻¹ * exp (-(β * (m * (sf m q - 1))))

/-- 補題（軽）：s ≥ 1（m > 0） -/
theorem sf_ge_one {m : ℝ} (hm : 0 < m) (q : Mom) : 1 ≤ sf m q := by
  have h : √1 ≤ √(1 + ‖q‖ ^ 2 / m) := sqrt_le_sqrt (by
    have : 0 ≤ ‖q‖ ^ 2 / m := by positivity
    linarith)
  rwa [sqrt_one] at h

/-- 補題（軽）：p = √m q では E = m s（m > 0） -/
theorem en_scaled {m : ℝ} (hm : 0 < m) (q : Mom) : en m (√m • q) = m * sf m q := by
  have hn : ‖√m • q‖ ^ 2 = m * ‖q‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt hm.le]
  have e : m ^ 2 + m * ‖q‖ ^ 2 = m ^ 2 * (1 + ‖q‖ ^ 2 / m) := by
    have := hm.ne'
    field_simp
    ring1
  unfold en sf
  rw [hn, e, sqrt_mul (by positivity), sqrt_sq hm.le]

/-- 計算（軽）：p = √m q では重みは m^{−j}e^{−βm} × s^{−j}e^{−βm(s − 1)}（m > 0） -/
theorem jw_scaled (β : ℝ) (j : ℕ) {m : ℝ} (hm : 0 < m) (q : Mom) :
    jw β j m (√m • q) = ((m ^ j)⁻¹ * exp (-(β * m))) * rw' β j m q := by
  have e : exp (-(β * (m * sf m q))) = exp (-(β * m)) * exp (-(β * (m * (sf m q - 1)))) := by
    rw [← exp_add]; congr 1; ring1
  unfold jw rw'
  rw [en_scaled hm, e, mul_pow, mul_inv]
  ring1

/-- 補題（中）：平均は尺度を変えた重みの比（m > 0）。測度の係数 m^{3/2} と m^{−j}e^{−βm} は約分される -/
theorem javg_scaled (β : ℝ) (j : ℕ) {m : ℝ} (hm : 0 < m) (φ : Mom → ℝ) :
    javg β j m φ = (∫ q, φ q * rw' β j m q) / ∫ q, rw' β j m q := by
  have hR : √m ≠ 0 := (sqrt_pos.2 hm).ne'
  have hc : (m ^ j)⁻¹ * exp (-(β * m)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero j hm.ne')) (exp_pos _).ne'
  have hK : |((√m) ^ Module.finrank ℝ Mom)⁻¹| ≠ 0 :=
    abs_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hR))
  have h1 := Measure.integral_comp_smul (volume : Measure Mom)
    (fun p => φ ((√m)⁻¹ • p) * jw β j m p) (√m)
  have h2 := Measure.integral_comp_smul (volume : Measure Mom) (fun p => jw β j m p) (√m)
  have e1 : ∀ q : Mom, φ ((√m)⁻¹ • √m • q) * jw β j m (√m • q)
      = ((m ^ j)⁻¹ * exp (-(β * m))) * (φ q * rw' β j m q) := fun q => by
    rw [smul_smul, inv_mul_cancel₀ hR, one_smul, jw_scaled β j hm]; ring1
  simp only [e1, smul_eq_mul] at h1
  simp only [jw_scaled β j hm, smul_eq_mul] at h2
  rw [integral_mul_left] at h1 h2
  unfold javg
  rw [← mul_div_mul_left _ _ hK, ← h1, ← h2, mul_div_mul_left _ _ hc]

/-- 補題（軽）：重みは q について連続（m > 0） -/
theorem rw'_continuous (β : ℝ) (j : ℕ) {m : ℝ} (hm : 0 < m) : Continuous (rw' β j m) := by
  have hs : Continuous (sf m) :=
    continuous_sqrt.comp (continuous_const.add ((continuous_norm.pow 2).div_const m))
  refine ((hs.pow j).inv₀ fun q => pow_ne_zero j ?_).mul
    (continuous_exp.comp (continuous_const.mul (continuous_const.mul (hs.sub continuous_const))).neg)
  exact (lt_of_lt_of_le one_pos (sf_ge_one hm q)).ne'

/-- 補題（中）：m ≥ 1 なら 0 ≤ 重み ≤ e^{−β(√(1 + |q|²) − 1)}。仮定：β ≥ 0 -/
theorem rw'_bound {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) {m : ℝ} (hm : 1 ≤ m) (q : Mom) :
    0 ≤ rw' β j m q ∧ rw' β j m q ≤ exp (-(β * (√(1 + ‖q‖ ^ 2) - 1))) := by
  have hs := sf_ge_one (lt_of_lt_of_le one_pos hm) q
  have hs0 : 0 < sf m q := lt_of_lt_of_le one_pos hs
  have h1 : (sf m q ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  have h2 : √(1 + ‖q‖ ^ 2) - 1 ≤ m * (sf m q - 1) :=
    CFT.FixThermo.nr_monotone (‖q‖ ^ 2) m (sq_nonneg _) hm
  have h3 : exp (-(β * (m * (sf m q - 1)))) ≤ exp (-(β * (√(1 + ‖q‖ ^ 2) - 1))) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 hβ))
  refine ⟨mul_nonneg (inv_nonneg.2 (pow_nonneg hs0.le j)) (exp_pos _).le, ?_⟩
  calc rw' β j m q ≤ 1 * exp (-(β * (m * (sf m q - 1)))) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact h3

/-- 補題（中）：優関数 e^{−β(√(1 + |q|²) − 1)} は ℝ³ で積分できる。仮定：β > 0 -/
theorem bound_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (fun q : Mom => exp (-(β * (√(1 + ‖q‖ ^ 2) - 1)))) := by
  have hr : (Module.finrank ℝ Mom : ℝ) < 4 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have hi := (integrable_one_add_norm (E := Mom) (μ := volume) hr).const_mul
    (exp β * (1 + 4 / β) ^ 4)
  have hc : Continuous (fun q : Mom => exp (-(β * (√(1 + ‖q‖ ^ 2) - 1)))) :=
    continuous_exp.comp (continuous_const.mul ((continuous_sqrt.comp
      (continuous_const.add (continuous_norm.pow 2))).sub continuous_const)).neg
  refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [norm_of_nonneg (exp_pos _).le]
  have hx : 0 ≤ ‖q‖ := norm_nonneg q
  generalize ‖q‖ = x at hx
  have hx1 : 0 < 1 + x := by linarith
  have h4 : (1 + x) ^ (-(4 : ℝ)) = ((1 + x) ^ 4)⁻¹ := by
    rw [rpow_neg hx1.le]
    congr 1
    exact_mod_cast rpow_natCast (1 + x) 4
  have h1 : x ≤ √(1 + x ^ 2) := by
    have := sqrt_le_sqrt (show x ^ 2 ≤ 1 + x ^ 2 by linarith)
    rwa [sqrt_sq hx] at this
  have h2 : 1 + x ≤ (1 + 4 / β) * exp (β * x / 4) := by
    have h3 : β * x / 4 + 1 ≤ exp (β * x / 4) := add_one_le_exp _
    have h5 : 0 < 1 + 4 / β := by positivity
    have h6 : (1 + 4 / β) * (β * x / 4 + 1) = 1 + x + (4 / β + β * x / 4) := by
      have := hβ.ne'
      field_simp
      ring1
    have h7 : 0 ≤ 4 / β + β * x / 4 := by positivity
    have h8 := mul_le_mul_of_nonneg_left h3 h5.le
    linarith
  have h3 : (1 + x) ^ 4 ≤ (1 + 4 / β) ^ 4 * exp (β * x) := by
    have h5 := pow_le_pow_left₀ hx1.le h2 4
    have h6 : exp (β * x / 4) ^ 4 = exp (β * x) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring1
    rwa [mul_pow, h6] at h5
  have h5 : exp (-(β * (√(1 + x ^ 2) - 1))) ≤ exp β * exp (-(β * x)) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h1 hβ.le
    linarith
  rw [h4]
  refine h5.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx1 4)]
  calc exp (-(β * x)) * (1 + x) ^ 4 ≤ exp (-(β * x)) * ((1 + 4 / β) ^ 4 * exp (β * x)) :=
        mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = (1 + 4 / β) ^ 4 * (exp (-(β * x)) * exp (β * x)) := by ring1
    _ = (1 + 4 / β) ^ 4 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- 補題（中）：重みの各点の極限は e^{−β|q|²/2} -/
theorem rw'_limit (β : ℝ) (j : ℕ) (q : Mom) :
    Tendsto (fun m => rw' β j m q) atTop (𝓝 (exp (-(β / 2) * ‖q‖ ^ 2))) := by
  have h0 : Tendsto (fun m : ℝ => 1 + ‖q‖ ^ 2 / m) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_add 1
  have h1 : Tendsto (fun m => sf m q) atTop (𝓝 1) := by
    have h := (continuous_sqrt.tendsto (1 + 0)).comp h0
    rw [add_zero, sqrt_one] at h
    exact h
  have h2 : Tendsto (fun m => (sf m q ^ j)⁻¹) atTop (𝓝 ((1 : ℝ) ^ j)⁻¹) :=
    (h1.pow j).inv₀ (by rw [one_pow]; exact one_ne_zero)
  have h3 : Tendsto (fun m => m * (sf m q - 1)) atTop (𝓝 (‖q‖ ^ 2 / 2)) :=
    CFT.FixThermo.nr_limit (‖q‖ ^ 2) (sq_nonneg _)
  have h4 := h2.mul ((continuous_exp.tendsto _).comp ((h3.const_mul β).neg))
  have e : ((1 : ℝ) ^ j)⁻¹ * exp (-(β * (‖q‖ ^ 2 / 2))) = exp (-(β / 2) * ‖q‖ ^ 2) := by
    rw [one_pow, inv_one, one_mul]; congr 1; ring1
  rw [e] at h4
  exact h4

/-- 優収束（定理・重）：有界で可測な φ について ∫φ·重み → ∫φ e^{−β|q|²/2}。仮定：β > 0 -/
theorem weight_integral_limit {β : ℝ} (hβ : 0 < β) (j : ℕ) {φ : Mom → ℝ} {C : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hC : ∀ q, |φ q| ≤ C) :
    Tendsto (fun m => ∫ q, φ q * rw' β j m q) atTop
      (𝓝 (∫ q, φ q * exp (-(β / 2) * ‖q‖ ^ 2))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => C * exp (-(β * (√(1 + ‖q‖ ^ 2) - 1)))) ?_ ?_ ((bound_integrable hβ).const_mul C) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact hφ.mul (rw'_continuous β j hm).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
    refine Eventually.of_forall fun q => ?_
    obtain ⟨h0, h1⟩ := rw'_bound hβ.le j hm q
    rw [norm_mul, norm_eq_abs, norm_of_nonneg h0]
    exact mul_le_mul (hC q) h1 h0 ((abs_nonneg _).trans (hC q))
  · exact Eventually.of_forall fun q => (rw'_limit β j q).const_mul (φ q)

/-- 計算（中）：∫e^{−β|q|²/2}d³q = (π/(β/2))^{3/2} > 0。仮定：β > 0 -/
theorem gauss_integral {β : ℝ} (hβ : 0 < β) :
    ∫ q : Mom, exp (-(β / 2) * ‖q‖ ^ 2) = (π / (β / 2)) ^ (3 / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Mom) (half_pos hβ)
  rw [h, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- 計算（中）：Maxwell 分布は規格化されている。仮定：β > 0 -/
theorem maxw_normalized {β : ℝ} (hβ : 0 < β) : ∫ q, maxw β q = 1 := by
  have hπ := pi_pos
  unfold maxw
  rw [integral_mul_left, gauss_integral hβ, ← mul_rpow (by positivity) (by positivity)]
  have e : β / (2 * π) * (π / (β / 2)) = 1 := by
    have := hβ.ne'
    field_simp
    ring1
  rw [e, one_rpow]

/-- 非相対論の極限（定理・重）：規格化した 3 次元の Jüttner 分布での有界な量 φ(p/√m) の平均は、
    m → ∞ で Maxwell 分布の平均に近づく。j は任意（j = 0 は d³p、j = 1 は d³p/E）。仮定：β > 0 -/
theorem juttner_to_maxwell_normalized {β : ℝ} (hβ : 0 < β) (j : ℕ) {φ : Mom → ℝ} {C : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hC : ∀ q, |φ q| ≤ C) :
    Tendsto (fun m => javg β j m φ) atTop (𝓝 (∫ q, φ q * maxw β q)) := by
  have hZ : 0 < (π / (β / 2)) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by have := pi_pos; positivity) _
  have h1 := weight_integral_limit hβ j hφ hC
  have h2 := weight_integral_limit hβ j (φ := fun _ => 1) (C := 1)
    aestronglyMeasurable_const (fun _ => by rw [abs_one])
  simp only [one_mul] at h2
  rw [gauss_integral hβ] at h2
  have h3 := h1.div h2 hZ.ne'
  have e : (∫ q, φ q * exp (-(β / 2) * ‖q‖ ^ 2)) / (π / (β / 2)) ^ (3 / 2 : ℝ)
      = ∫ q, φ q * maxw β q := by
    have hk : (β / (2 * π)) ^ (3 / 2 : ℝ) * (π / (β / 2)) ^ (3 / 2 : ℝ) = 1 := by
      have h := maxw_normalized hβ
      unfold maxw at h
      rwa [integral_mul_left, gauss_integral hβ] at h
    have e1 : ∀ q : Mom, φ q * maxw β q
        = (β / (2 * π)) ^ (3 / 2 : ℝ) * (φ q * exp (-(β / 2) * ‖q‖ ^ 2)) := fun q => by
      unfold maxw; ring1
    simp only [e1]
    rw [integral_mul_left, div_eq_iff hZ.ne']
    linear_combination -(∫ q, φ q * exp (-(β / 2) * ‖q‖ ^ 2)) * hk
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  exact (javg_scaled β j hm φ).symm

/-- 規格化の積分の極限（定理・中）：∫E^{−j}e^{−βE}d³p を m^{3/2}·m^{−j}e^{−βm} で割ったもの
    （= 尺度を変えた重みの積分）は (2π/β)^{3/2} に近づく。仮定：β > 0 -/
theorem normalization_limit {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    Tendsto (fun m => ∫ q, rw' β j m q) atTop (𝓝 ((π / (β / 2)) ^ (3 / 2 : ℝ))) := by
  have h2 := weight_integral_limit hβ j (φ := fun _ => 1) (C := 1)
    aestronglyMeasurable_const (fun _ => by rw [abs_one])
  simp only [one_mul] at h2
  rwa [gauss_integral hβ] at h2

/-! ### 座標 Q = m/E -/

/-- 座標 Q = m/E（計算・中）：0 < Q ≤ 1、E = m/Q、|p|² = m²(1 − Q²)/Q²、
    重みは e^{−βE} = e^{−βm/Q}、p = √m q では Q = 1/√(1 + |q|²/m)。仮定：m > 0 -/
theorem q_coord (β : ℝ) {m : ℝ} (hm : 0 < m) (p : Mom) :
    0 < m / en m p ∧ m / en m p ≤ 1 ∧ en m p = m / (m / en m p) ∧
      ‖p‖ ^ 2 = m ^ 2 * (1 - (m / en m p) ^ 2) / (m / en m p) ^ 2 ∧
      exp (-(β * en m p)) = exp (-(β * (m / (m / en m p)))) ∧
      m / en m (√m • p) = 1 / √(1 + ‖p‖ ^ 2 / m) := by
  have hE2 : en m p ^ 2 = m ^ 2 + ‖p‖ ^ 2 := sq_sqrt (by positivity)
  have hE : 0 < en m p := sqrt_pos.2 (by positivity)
  have hle : m ≤ en m p := by
    have := sqrt_le_sqrt (show m ^ 2 ≤ m ^ 2 + ‖p‖ ^ 2 by have := sq_nonneg ‖p‖; linarith)
    rwa [sqrt_sq hm.le] at this
  have e1 : en m p = m / (m / en m p) := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hm.ne']
  refine ⟨div_pos hm hE, (div_le_one hE).2 hle, e1, ?_, by rw [← e1], ?_⟩
  · have hm' := hm.ne'
    have hE' := hE.ne'
    have h : ‖p‖ ^ 2 = en m p ^ 2 - m ^ 2 := by rw [hE2]; ring1
    rw [h]
    field_simp
  · rw [en_scaled hm, ← div_div, div_self hm.ne']
    rfl

/-- Q の平均の極限（定理・中）：Jüttner 分布での Q = m/E の平均は m → ∞ で 1 に近づく。仮定：β > 0 -/
theorem q_mean_limit {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    Tendsto (fun m => (∫ p, m / en m p * jw β j m p) / ∫ p, jw β j m p) atTop (𝓝 1) := by
  have hZ : 0 < (π / (β / 2)) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by have := pi_pos; positivity) _
  have h := (normalization_limit hβ (j + 1)).div (normalization_limit hβ j) hZ.ne'
  rw [div_self hZ.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hR : √m ≠ 0 := (sqrt_pos.2 hm).ne'
  have hj := javg_scaled β j hm (fun q => (sf m q)⁻¹)
  have e1 : ∀ q : Mom, (sf m q)⁻¹ * rw' β j m q = rw' β (j + 1) m q := fun q => by
    unfold rw'
    rw [pow_succ, mul_inv]
    ring1
  simp only [e1] at hj
  show (∫ q, rw' β (j + 1) m q) / ∫ q, rw' β j m q = _
  rw [← hj]
  unfold javg
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e2 : en m p = m * sf m ((√m)⁻¹ • p) := by
    have := en_scaled hm ((√m)⁻¹ • p)
    rwa [smul_smul, mul_inv_cancel₀ hR, one_smul] at this
  show (sf m ((√m)⁻¹ • p))⁻¹ * jw β j m p = m / en m p * jw β j m p
  rw [e2, ← div_div, div_self hm.ne', one_div]

/-! ### 測度 d³p/E の不変性 -/

/-- 不変測度（計算・中）：p₁ の向きのブースト p₁′ = c p₁ + s E、E = √(μ² + p₁²)（c² − s² = 1、c > 0、
    μ² = m² + 残りの成分の 2 乗）で、E′ = c E + s p₁ > 0、E′² = μ² + p₁′²、dp₁′/dp₁ = E′/E。
    したがって dp₁/E は変わらない。仮定：μ ≠ 0 -/
theorem boost_measure (μ c s : ℝ) (hμ : μ ≠ 0) (hc : 0 < c) (hcs : c ^ 2 - s ^ 2 = 1) (x : ℝ) :
    HasDerivAt (fun y => c * y + s * √(μ ^ 2 + y ^ 2))
      ((c * √(μ ^ 2 + x ^ 2) + s * x) / √(μ ^ 2 + x ^ 2)) x ∧
    0 < c * √(μ ^ 2 + x ^ 2) + s * x ∧
    (c * √(μ ^ 2 + x ^ 2) + s * x) ^ 2 = μ ^ 2 + (c * x + s * √(μ ^ 2 + x ^ 2)) ^ 2 := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hp : 0 < μ ^ 2 + x ^ 2 := by positivity
  have hE : 0 < √(μ ^ 2 + x ^ 2) := sqrt_pos.2 hp
  have hE2 : √(μ ^ 2 + x ^ 2) ^ 2 = μ ^ 2 + x ^ 2 := sq_sqrt hp.le
  have h3 : (c * √(μ ^ 2 + x ^ 2) + s * x) ^ 2 = μ ^ 2 + (c * x + s * √(μ ^ 2 + x ^ 2)) ^ 2 := by
    linear_combination μ ^ 2 * hcs + (c ^ 2 - s ^ 2) * hE2
  refine ⟨?_, ?_, h3⟩
  · have h1 : HasDerivAt (fun y : ℝ => μ ^ 2 + y ^ 2) (2 * x) x := by
      refine ((hasDerivAt_pow 2 x).const_add (μ ^ 2)).congr_deriv ?_
      norm_num
    refine (((hasDerivAt_id' x).const_mul c).add ((h1.sqrt hp.ne').const_mul s)).congr_deriv ?_
    have := hE.ne'
    field_simp
    ring1
  · have h4 : (s * x) ^ 2 < (c * √(μ ^ 2 + x ^ 2)) ^ 2 := by
      have e : (c * √(μ ^ 2 + x ^ 2)) ^ 2 - (s * x) ^ 2 = c ^ 2 * μ ^ 2 + x ^ 2 := by
        linear_combination c ^ 2 * hE2 + x ^ 2 * hcs
      have : 0 < c ^ 2 * μ ^ 2 + x ^ 2 := by positivity
      linarith
    have h5 := abs_lt_of_sq_lt_sq h4 (mul_pos hc hE).le
    have h6 := (abs_lt.1 (by rwa [abs_mul] at h5 ⊢ : |s * x| < c * √(μ ^ 2 + x ^ 2))).1
    linarith

/-- IX.27 の組立て（定理・重）：β > 0 のとき
    (1) 規格化した 3 次元の Jüttner 分布（重み E^{−j}e^{−βE}、j = 0 は d³p、j = 1 は d³p/E）での
        有界な可測関数 φ(p/√m) の平均は、m → ∞ で規格化した Maxwell 分布の平均に近づく。
    (2) 規格化の積分は、尺度を変えると (2π/β)^{3/2} に近づく。
    (3) 座標 Q = m/E は (0, 1] にあり、E = m/Q、|p|² = m²(1 − Q²)/Q²。Q の平均は 1 に近づく。
    (2) と元の積分の関係は `javg_scaled`。`boost_measure` は一方向のブーストのヤコビアンの計算で、
    測度としての不変性の定理ではない -/
theorem ix27_headline {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    (∀ (φ : Mom → ℝ) (C : ℝ), AEStronglyMeasurable φ volume → (∀ q, |φ q| ≤ C) →
      Tendsto (fun m => (∫ p, φ ((√m)⁻¹ • p) * ((en m p ^ j)⁻¹ * exp (-(β * en m p))))
          / ∫ p, (en m p ^ j)⁻¹ * exp (-(β * en m p))) atTop (𝓝 (∫ q, φ q * maxw β q))) ∧
    ∫ q, maxw β q = 1 ∧
    Tendsto (fun m => ∫ q, rw' β j m q) atTop (𝓝 ((π / (β / 2)) ^ (3 / 2 : ℝ))) ∧
    (∀ m, 0 < m → ∀ p : Mom, 0 < m / en m p ∧ m / en m p ≤ 1 ∧ en m p = m / (m / en m p) ∧
      ‖p‖ ^ 2 = m ^ 2 * (1 - (m / en m p) ^ 2) / (m / en m p) ^ 2) ∧
    Tendsto (fun m => (∫ p, m / en m p * ((en m p ^ j)⁻¹ * exp (-(β * en m p))))
      / ∫ p, (en m p ^ j)⁻¹ * exp (-(β * en m p))) atTop (𝓝 1) := by
  refine ⟨fun φ C hφ hC => juttner_to_maxwell_normalized hβ j hφ hC, maxw_normalized hβ,
    normalization_limit hβ j, fun m hm p => ?_, q_mean_limit hβ j⟩
  obtain ⟨a, b, c, d, _⟩ := q_coord β hm p
  exact ⟨a, b, c, d⟩

end CFT.Juttner
