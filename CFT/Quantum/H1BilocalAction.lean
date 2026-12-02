/-
  H1 ホログラフィー・第2段 (b) (H1-2b) (2026-11-22 夜間):
  Schwarzian の作用への物質の結合 — bilocal 作用の形

  Schwarzian 理論では、次元 Δ の物質 primary は再パラメータ化 f の
  もとで bilocal 核
    K_f(τ₁, τ₂) = (f'(τ₁) f'(τ₂) / (f(τ₁) − f(τ₂))²)^Δ
  を通して結合する (Maldacena–Stanford–Yang 2016 §4–§5 の標準形;
  bilocal 作用は ∫∫ J(τ₁) K_f(τ₁, τ₂) J(τ₂) dτ₁ dτ₂ の形)。
  この段では、その核の辞書を Lean で形式化する:
  * 対称性 K(τ₁, τ₂) = K(τ₂, τ₁)。
  * f = id では K = (τ₁−τ₂)^{-2Δ} = G₀ (H1-2a の零温度二点関数)。
  * 熱写像 f(τ) = tan(πτ/β_T) では K = G_Δ(β_T, τ₁−τ₂)
    (H1-2a の熱二点関数)。tan の差の公式による。
  * 共変性 (合成則): K_{f∘g} = (g'(τ₁) g'(τ₂))^Δ · K_f(g(τ₁), g(τ₂))。
  * Möbius 不変性: ad − bc = 1 なら K_{m∘f} = K_f。
    すなわち bilocal 核は Schwarzian の SL(2, ℝ) ゲージ対称性を保つ。
  * 短距離形: 比は 1/(τ₁−τ₂)² × (傾きの比)²。
  * bilocal 作用の密度 J(τ₁) K J(τ₂) の熱写像での表示。
  sympy・mpmath で照合済み (/tmp/h1b_check.py)。
  注意: 作用自体の二重積分はこの段では定義しない
  (密度のレベルまで。積分には核の可積分性の議論が要る)。
  β_T (逆温度) と QG5 の β (結合定数) は別物 (H1-1 の注意どおり)。
  定理 21 件、定義 6 件。
-/
import CFT.Quantum.H1MatterCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

namespace CFT.H1

open scoped Topology

variable {βT τ₁ τ₂ : ℝ}

/-- bilocal 核の実の比 R_f(τ₁, τ₂) = f'(τ₁)f'(τ₂)/(f(τ₁)−f(τ₂))²。 -/
noncomputable def h1BilocalRatio (f f' : ℝ → ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  f' τ₁ * f' τ₂ / (f τ₁ - f τ₂) ^ 2

/-- bilocal 核 K_f(τ₁, τ₂) = R_f(τ₁, τ₂)^Δ (複素冪)。 -/
noncomputable def h1BilocalKernel (Δ : ℂ) (f f' : ℝ → ℝ) (τ₁ τ₂ : ℝ) : ℂ :=
  ((h1BilocalRatio f f' τ₁ τ₂ : ℝ) : ℂ) ^ Δ

/-- 熱写像 f(τ) = tan(πτ/β_T)。 -/
noncomputable def h1ThermalMap (βT : ℝ) (τ : ℝ) : ℝ := Real.tan (Real.pi * τ / βT)

/-- 熱写像の微分 f'(τ) = (π/β_T)/cos²(πτ/β_T)。 -/
noncomputable def h1ThermalMapDeriv (βT : ℝ) (τ : ℝ) : ℝ :=
  (Real.pi / βT) / Real.cos (Real.pi * τ / βT) ^ 2

/-- Möbius 写像 m(x) = (a x + b)/(c x + d)。 -/
noncomputable def h1MoebiusMap (a b c d : ℝ) (x : ℝ) : ℝ := (a * x + b) / (c * x + d)

/-- bilocal 作用の密度 (被積分関数): J(τ₁) K_f(τ₁, τ₂) J(τ₂)。 -/
noncomputable def h1BilocalDensity (Δ : ℂ) (f f' : ℝ → ℝ) (J : ℝ → ℂ) (τ₁ τ₂ : ℝ) : ℂ :=
  J τ₁ * h1BilocalKernel Δ f f' τ₁ τ₂ * J τ₂

/-- 補助: 正の実数の二乗の複素冪 ((A²:ℝ):ℂ)^Δ = ((A:ℝ):ℂ)^(2Δ)。 -/
theorem h1_cpow_ofReal_sq {A : ℝ} {Δ : ℂ} (hA : 0 < A) :
    (((A ^ 2 : ℝ) : ℂ) ^ Δ) = ((A : ℝ) : ℂ) ^ (2 * Δ) := by
  have hA' : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hA
  have h2 : ((A ^ 2 : ℝ) : ℂ) = ((A : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [h2, Complex.cpow_def_of_ne_zero (pow_ne_zero 2 hA'),
    Complex.cpow_def_of_ne_zero hA']
  have hlog : Complex.log (((A : ℝ) : ℂ) ^ 2) = 2 * Complex.log ((A : ℝ) : ℂ) := by
    rw [← h2, ← Complex.ofReal_log (show (0:ℝ) ≤ A ^ 2 by positivity),
      Real.log_pow]
    push_cast
    rw [Complex.ofReal_log (le_of_lt hA)]
  rw [hlog]
  congr 1
  ring

/-- 補助: 正の実数の積の複素冪は積に分かれる。 -/
theorem h1_ofReal_mul_cpow {a b : ℝ} {Δ : ℂ} (ha : 0 < a) (hb : 0 < b) :
    (((a * b : ℝ) : ℂ) ^ Δ) = ((a : ℝ) : ℂ) ^ Δ * ((b : ℝ) : ℂ) ^ Δ := by
  have ha' : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hb' : ((b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  have hab : ((a * b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (mul_pos ha hb)
  have hlog : Complex.log (((a * b : ℝ) : ℂ))
      = Complex.log ((a : ℝ) : ℂ) + Complex.log ((b : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (le_of_lt (mul_pos ha hb)),
      Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
    push_cast
    rw [Complex.ofReal_log (le_of_lt ha), Complex.ofReal_log (le_of_lt hb)]
  rw [Complex.cpow_def_of_ne_zero hab, Complex.cpow_def_of_ne_zero ha',
    Complex.cpow_def_of_ne_zero hb', ← Complex.exp_add, hlog]
  congr 1
  ring

/-- bilocal 比の対称性。 -/
theorem h1_bilocal_ratio_symm (f f' : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    h1BilocalRatio f f' τ₁ τ₂ = h1BilocalRatio f f' τ₂ τ₁ := by
  unfold h1BilocalRatio
  rw [mul_comm (f' τ₁) (f' τ₂),
    show (f τ₁ - f τ₂) ^ 2 = (f τ₂ - f τ₁) ^ 2 by ring]

/-- bilocal 核の対称性。 -/
theorem h1_bilocal_kernel_symm (Δ : ℂ) (f f' : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    h1BilocalKernel Δ f f' τ₁ τ₂ = h1BilocalKernel Δ f f' τ₂ τ₁ := by
  unfold h1BilocalKernel
  rw [h1_bilocal_ratio_symm]

/-- f = id のとき比は 1/(τ₁−τ₂)²。 -/
theorem h1_bilocal_ratio_id (τ₁ τ₂ : ℝ) :
    h1BilocalRatio id (fun _ => 1) τ₁ τ₂ = 1 / (τ₁ - τ₂) ^ 2 := by
  unfold h1BilocalRatio
  simp

/-- f = id のとき核は ((1/(τ₁−τ₂)²:ℝ):ℂ)^Δ。 -/
theorem h1_bilocal_kernel_id (Δ : ℂ) (τ₁ τ₂ : ℝ) :
    h1BilocalKernel Δ id (fun _ => 1) τ₁ τ₂
      = (((1 / (τ₁ - τ₂) ^ 2 : ℝ) : ℂ)) ^ Δ := by
  unfold h1BilocalKernel
  rw [h1_bilocal_ratio_id]

/-- f = id のとき核は零温度二点関数 G₀(τ₁−τ₂) (τ₁ > τ₂)。 -/
theorem h1_bilocal_kernel_id_zero_temp (Δ : ℂ) {τ₁ τ₂ : ℝ} (h : τ₂ < τ₁) :
    h1BilocalKernel Δ id (fun _ => 1) τ₁ τ₂ = h1ZeroTempTwoPoint Δ (τ₁ - τ₂) := by
  rw [h1_bilocal_kernel_id]
  unfold h1ZeroTempTwoPoint
  have hd : 0 < τ₁ - τ₂ := sub_pos.mpr h
  have h1 : (1 : ℝ) / (τ₁ - τ₂) ^ 2 = ((τ₁ - τ₂)⁻¹) ^ 2 := by
    rw [one_div, inv_pow]
  rw [h1, h1_cpow_ofReal_sq (show (0:ℝ) < (τ₁ - τ₂)⁻¹ by positivity)]
  have hinv : (((τ₁ - τ₂)⁻¹ : ℝ) : ℂ) = ((τ₁ - τ₂ : ℝ) : ℂ)⁻¹ := by
    push_cast; ring
  rw [hinv, Complex.inv_cpow]
  · rw [← Complex.cpow_neg]
    congr 1
    ring
  · rw [Complex.arg_ofReal_of_nonneg (le_of_lt hd)]
    exact Real.pi_pos.ne

/-- tan の差の公式。 -/
theorem h1_tan_sub (a b : ℝ) (hca : Real.cos a ≠ 0) (hcb : Real.cos b ≠ 0) :
    Real.tan a - Real.tan b
      = Real.sin (a - b) / (Real.cos a * Real.cos b) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
  field_simp

/-- 熱写像の微分: tan の微分は 1/cos²。 -/
theorem h1_tan_hasDerivAt {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
  have h := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcos
  rw [show (fun y => Real.sin y / Real.cos y) = Real.tan from
    funext (fun y => (Real.tan_eq_sin_div_cos y).symm)] at h
  convert h using 1
  field_simp
  rw [← Real.sin_sq_add_cos_sq]
  ring

/-- 熱写像の微分 (鎖則)。 -/
theorem h1_thermal_map_hasDerivAt {βT τ : ℝ}
    (hcos : Real.cos (Real.pi * τ / βT) ≠ 0) :
    HasDerivAt (h1ThermalMap βT) (h1ThermalMapDeriv βT τ) τ := by
  have hg : HasDerivAt (fun τ => Real.pi * τ / βT) (Real.pi / βT) τ := by
    have h := (hasDerivAt_id τ).const_mul (Real.pi / βT)
    simp only [id_eq, mul_one] at h
    have hfun : (fun τ => Real.pi * τ / βT) = (fun y => Real.pi / βT * y) := by
      funext y
      rw [div_mul_eq_mul_div]
    rw [hfun]
    exact h
  have h := (h1_tan_hasDerivAt hcos).comp τ hg
  have hfun : h1ThermalMap βT = Real.tan ∘ (fun τ => Real.pi * τ / βT) := by
    funext y
    rfl
  rw [hfun]
  convert h using 1
  unfold h1ThermalMapDeriv
  rw [div_eq_mul_inv, one_div]
  exact mul_comm _ _

/-- 熱写像のとき比は (π/(β_T sin(π(τ₁−τ₂)/β_T)))²。 -/
theorem h1_bilocal_ratio_thermal {βT τ₁ τ₂ : ℝ} (hβ : 0 < βT)
    (hc1 : Real.cos (Real.pi * τ₁ / βT) ≠ 0)
    (hc2 : Real.cos (Real.pi * τ₂ / βT) ≠ 0)
    (hsin : 0 < Real.sin (Real.pi * (τ₁ - τ₂) / βT)) :
    h1BilocalRatio (h1ThermalMap βT) (h1ThermalMapDeriv βT) τ₁ τ₂
      = (Real.pi / (βT * Real.sin (Real.pi * (τ₁ - τ₂) / βT))) ^ 2 := by
  unfold h1BilocalRatio h1ThermalMap h1ThermalMapDeriv
  have hsub : Real.pi * τ₁ / βT - Real.pi * τ₂ / βT
      = Real.pi * (τ₁ - τ₂) / βT := by
    field_simp
    ring
  rw [show Real.tan (Real.pi * τ₁ / βT) - Real.tan (Real.pi * τ₂ / βT)
      = Real.sin (Real.pi * (τ₁ - τ₂) / βT)
        / (Real.cos (Real.pi * τ₁ / βT) * Real.cos (Real.pi * τ₂ / βT)) by
    rw [← hsub]
    exact h1_tan_sub _ _ hc1 hc2]
  field_simp
  ring

/-- 熱写像のとき核は H1-2a の熱二点関数 G_Δ(β_T, τ₁−τ₂)。 -/
theorem h1_bilocal_kernel_thermal (Δ : ℂ) {βT τ₁ τ₂ : ℝ} (hβ : 0 < βT)
    (hc1 : Real.cos (Real.pi * τ₁ / βT) ≠ 0)
    (hc2 : Real.cos (Real.pi * τ₂ / βT) ≠ 0)
    (hsin : 0 < Real.sin (Real.pi * (τ₁ - τ₂) / βT)) :
    h1BilocalKernel Δ (h1ThermalMap βT) (h1ThermalMapDeriv βT) τ₁ τ₂
      = h1TwoPoint Δ βT (τ₁ - τ₂) := by
  unfold h1BilocalKernel h1TwoPoint h1TwoPointFactor
  rw [h1_bilocal_ratio_thermal hβ hc1 hc2 hsin]
  exact h1_cpow_ofReal_sq (by positivity)

/-- 短距離形: 比は 1/(τ₁−τ₂)² × (傾きの比)²。 -/
theorem h1_bilocal_ratio_slope (f f' : ℝ → ℝ) {τ₁ τ₂ : ℝ} (hne : τ₁ ≠ τ₂)
    (hf : f τ₁ - f τ₂ ≠ 0) :
    h1BilocalRatio f f' τ₁ τ₂
      = 1 / (τ₁ - τ₂) ^ 2
        * (f' τ₁ * f' τ₂ / ((f τ₁ - f τ₂) / (τ₁ - τ₂)) ^ 2) := by
  unfold h1BilocalRatio
  have hsub : τ₁ - τ₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp

/-- 共変性 (合成則): 比のレベル。 -/
theorem h1_bilocal_ratio_covariance (f f' g g' : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    h1BilocalRatio (f ∘ g) (fun τ => f' (g τ) * g' τ) τ₁ τ₂
      = g' τ₁ * g' τ₂ * h1BilocalRatio f f' (g τ₁) (g τ₂) := by
  unfold h1BilocalRatio
  simp only [Function.comp_apply]
  rw [← mul_div_assoc]
  congr 1
  ring

/-- 共変性 (合成則): 核のレベル。 -/
theorem h1_bilocal_kernel_covariance (Δ : ℂ) (f f' g g' : ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (hg1 : 0 < g' τ₁) (hg2 : 0 < g' τ₂)
    (hR : 0 < h1BilocalRatio f f' (g τ₁) (g τ₂)) :
    h1BilocalKernel Δ (f ∘ g) (fun τ => f' (g τ) * g' τ) τ₁ τ₂
      = ((g' τ₁ * g' τ₂ : ℝ) : ℂ) ^ Δ * h1BilocalKernel Δ f f' (g τ₁) (g τ₂) := by
  unfold h1BilocalKernel
  rw [h1_bilocal_ratio_covariance]
  exact h1_ofReal_mul_cpow (mul_pos hg1 hg2) hR

/-- Möbius 写像の差の公式。 -/
theorem h1_moebius_diff (a b c d x₁ x₂ : ℝ) (hd1 : c * x₁ + d ≠ 0)
    (hd2 : c * x₂ + d ≠ 0) :
    h1MoebiusMap a b c d x₁ - h1MoebiusMap a b c d x₂
      = (a * d - b * c) * (x₁ - x₂) / ((c * x₁ + d) * (c * x₂ + d)) := by
  unfold h1MoebiusMap
  field_simp
  ring

/-- Möbius 写像の微分は (ad−bc)/(c x + d)²。 -/
theorem h1_moebius_hasDerivAt (a b c d x : ℝ) (hd : c * x + d ≠ 0) :
    HasDerivAt (h1MoebiusMap a b c d) ((a * d - b * c) / (c * x + d) ^ 2) x := by
  have h1 : HasDerivAt (fun x => a * x + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 : HasDerivAt (fun x => c * x + d) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const d
  have h := h1.div h2 hd
  unfold h1MoebiusMap
  convert h using 1
  field_simp
  ring

/-- Möbius 不変性 (SL(2, ℝ) ゲージ): 比のレベル。 -/
theorem h1_bilocal_ratio_moebius (f f' : ℝ → ℝ) (a b c d : ℝ) (τ₁ τ₂ : ℝ)
    (hdet : a * d - b * c = 1)
    (hd1 : c * f τ₁ + d ≠ 0) (hd2 : c * f τ₂ + d ≠ 0)
    (hf : f τ₁ - f τ₂ ≠ 0) :
    h1BilocalRatio (h1MoebiusMap a b c d ∘ f)
        (fun τ => (a * d - b * c) / (c * f τ + d) ^ 2 * f' τ) τ₁ τ₂
      = h1BilocalRatio f f' τ₁ τ₂ := by
  unfold h1BilocalRatio
  simp only [Function.comp_apply]
  rw [h1_moebius_diff a b c d (f τ₁) (f τ₂) hd1 hd2, hdet]
  field_simp
  ring

/-- Möbius 不変性 (SL(2, ℝ) ゲージ): 核のレベル。 -/
theorem h1_bilocal_kernel_moebius (Δ : ℂ) (f f' : ℝ → ℝ) (a b c d : ℝ) (τ₁ τ₂ : ℝ)
    (hdet : a * d - b * c = 1)
    (hd1 : c * f τ₁ + d ≠ 0) (hd2 : c * f τ₂ + d ≠ 0)
    (hf : f τ₁ - f τ₂ ≠ 0) :
    h1BilocalKernel Δ (h1MoebiusMap a b c d ∘ f)
        (fun τ => (a * d - b * c) / (c * f τ + d) ^ 2 * f' τ) τ₁ τ₂
      = h1BilocalKernel Δ f f' τ₁ τ₂ := by
  unfold h1BilocalKernel
  rw [h1_bilocal_ratio_moebius f f' a b c d τ₁ τ₂ hdet hd1 hd2 hf]

/-- bilocal 作用の密度の熱写像での表示。 -/
theorem h1_bilocal_density_thermal (Δ : ℂ) (J : ℝ → ℂ) {βT τ₁ τ₂ : ℝ} (hβ : 0 < βT)
    (hc1 : Real.cos (Real.pi * τ₁ / βT) ≠ 0)
    (hc2 : Real.cos (Real.pi * τ₂ / βT) ≠ 0)
    (hsin : 0 < Real.sin (Real.pi * (τ₁ - τ₂) / βT)) :
    h1BilocalDensity Δ (h1ThermalMap βT) (h1ThermalMapDeriv βT) J τ₁ τ₂
      = J τ₁ * h1TwoPoint Δ βT (τ₁ - τ₂) * J τ₂ := by
  unfold h1BilocalDensity
  rw [h1_bilocal_kernel_thermal Δ hβ hc1 hc2 hsin]

/-- まとめ: bilocal 核は f = id では零温度二点関数に、熱写像では熱二点関数になる。 -/
theorem h1_bilocal_summary (Δ : ℂ) {βT τ₁ τ₂ : ℝ} (hβ : 0 < βT) (h : τ₂ < τ₁)
    (hc1 : Real.cos (Real.pi * τ₁ / βT) ≠ 0)
    (hc2 : Real.cos (Real.pi * τ₂ / βT) ≠ 0)
    (hsin : 0 < Real.sin (Real.pi * (τ₁ - τ₂) / βT)) :
    h1BilocalKernel Δ id (fun _ => 1) τ₁ τ₂ = h1ZeroTempTwoPoint Δ (τ₁ - τ₂)
      ∧ h1BilocalKernel Δ (h1ThermalMap βT) (h1ThermalMapDeriv βT) τ₁ τ₂
        = h1TwoPoint Δ βT (τ₁ - τ₂) :=
  ⟨h1_bilocal_kernel_id_zero_temp Δ h,
    h1_bilocal_kernel_thermal Δ hβ hc1 hc2 hsin⟩

end CFT.H1
