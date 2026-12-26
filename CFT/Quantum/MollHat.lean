/-
  磨いた関数は試験関数の Fourier 変換（VI.8、流れによる不変の道具）。

      w_δ(z) = ∫k(x)w(z − δτ(x))dx、  k(x) = ρ(x₁)κ(x₂) ≥ 0、  τ(x) = (x₁, x₂·)
  について、w_δ = b̂（`sm_hat`）。
-/
import CFT.Quantum.MollTest

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {K O : Set E} {δ c : ℝ} {w : E × (E →L[ℝ] ℝ) → ℝ}

/-- 核 k（定義） -/
noncomputable def kk (μ : Measure E) (x : E × Vn E) : ℝ := bu E x.1 * kap μ x.2

/-- 磨いた関数（定義） -/
noncomputable def sm (μ : Measure E) (δ : ℝ) (w : E × (E →L[ℝ] ℝ) → ℝ) (z : E × (E →L[ℝ] ℝ)) : ℝ := ∫ x : E × Vn E, kk μ x * w (z - δ • ta x) ∂(μ.prod volume)

theorem ta_sub (z x : E × Vn E) (δ : ℝ) : ta z - δ • ta x = ta (z - δ • x) := by
  refine Prod.ext rfl ?_
  show dl z.2 - δ • dl x.2 = dl (z.2 - δ • x.2)
  ext v
  simp [dl, inner_sub_left, inner_smul_left]

theorem ex_add (P P' : Vn E) (y : E) : ex (P + P') y = ex P y * ex P' y := by
  unfold ex
  rw [← Complex.exp_add, inner_add_left]
  congr 1
  push_cast
  ring

/-- 定数（定義） -/
noncomputable def cX (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) : ℝ := |(δ ^ Module.finrank ℝ (E × Vn E))⁻¹|
/-- 定数（定義） -/
noncomputable def cE (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) : ℝ := |((δ⁻¹) ^ Module.finrank ℝ E)⁻¹|

/-- 補題（重）：変数の取り替え -/
theorem sm_shift (δ : ℝ) (hδ : 0 < δ) (w : E × (E →L[ℝ] ℝ) → ℝ) (z : E × Vn E) :
    sm μ δ w (ta z) = cX E δ * ∫ x : E × Vn E, kk μ (δ⁻¹ • (z - x)) * w (ta x) ∂(μ.prod volume) := by
  have h1 : sm μ δ w (ta z) = ∫ x : E × Vn E, (fun u : E × Vn E => kk μ (δ⁻¹ • u) * w (ta (z - u))) (δ • x) ∂(μ.prod volume) := by
    unfold sm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show kk μ x * w (ta z - δ • ta x) = kk μ (δ⁻¹ • δ • x) * w (ta (z - δ • x))
    rw [ta_sub, inv_smul_smul₀ hδ.ne']
  rw [h1, Measure.integral_comp_smul, smul_eq_mul]
  congr 1
  rw [← integral_sub_left_eq_self (fun u : E × Vn E => kk μ (δ⁻¹ • u) * w (ta (z - u))) (μ.prod volume) z]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show kk μ (δ⁻¹ • (z - x)) * w (ta (z - (z - x))) = _
  rw [sub_sub_cancel]

/-- 補題（重）：κ の伸縮 -/
theorem kap_scale (hδ : 0 < δ) (P : Vn E) : ((kap μ (δ⁻¹ • P) : ℝ) : ℂ) = (cE E δ : ℂ) * ∫ y, wc μ 0 (δ • y) * ex P y ∂μ := by
  rw [kap_eq]
  have h1 : ∫ y, wc μ 0 y * ex (δ⁻¹ • P) y ∂μ = ∫ y, (fun y : E => wc μ 0 (δ • y) * ex P y) (δ⁻¹ • y) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show wc μ 0 y * ex (δ⁻¹ • P) y = wc μ 0 (δ • δ⁻¹ • y) * ex P (δ⁻¹ • y)
    rw [smul_inv_smul₀ hδ.ne']
    unfold ex
    rw [map_smul, inner_smul_left, inner_smul_right]
    rfl
  rw [h1, Measure.integral_comp_smul]
  exact Complex.real_smul

/-- 定理（重）：Fubini -/
theorem moll_fub (h : Wt K δ w) (hδ : 0 < δ) (q : E) (P : Vn E) :
    ∫ x : E × Vn E, (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ∫ y, wc μ 0 (δ • y) * ex (P - x.2) y ∂μ) ∂(μ.prod volume)
      = ∫ y, wc μ 0 (δ • y) * Bm μ w δ q y * ex P y ∂μ := by
  obtain ⟨cw, sw⟩ := h.wt
  have sW : HasCompactSupport fun y : E => wc μ 0 (δ • y) := (wc_cpt (μ := μ) (P0 := 0)).comp_smul hδ.ne'
  have cW : Continuous fun y : E => wc μ 0 (δ • y) := (wc_smooth (μ := μ) (P0 := 0) 0).continuous.comp (continuous_const_smul δ)
  let F : E × Vn E → E → ℂ := fun x y => (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * (wc μ 0 (δ • y) * ex (P - x.2) y))
  have cF : Continuous (Function.uncurry F) := by
    have a1 : Continuous fun z : (E × Vn E) × E => (w (ta z.1) : ℂ) := cw.comp continuous_fst
    have a0 : Continuous fun z : (E × Vn E) × E => δ⁻¹ • (q - z.1.1) := by fun_prop
    have a2 : Continuous fun z : (E × Vn E) × E => ((bu E (δ⁻¹ • (q - z.1.1)) : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((bu E).continuous.comp a0)
    have a3 : Continuous fun z : (E × Vn E) × E => wc μ 0 (δ • z.2) := cW.comp continuous_snd
    have a5 : Continuous fun z : (E × Vn E) × E => (P - z.1.2, z.2) := by fun_prop
    have a4 : Continuous fun z : (E × Vn E) × E => ex (P - z.1.2) z.2 := ex_cont.comp a5
    exact a1.mul (a2.mul (a3.mul a4))
  have sF : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro (sw.isCompact.prod sW.isCompact) fun z hz => ?_
    show (w (ta z.1) : ℂ) * (((bu E (δ⁻¹ • (q - z.1.1)) : ℝ) : ℂ) * (wc μ 0 (δ • z.2) * ex (P - z.1.2) z.2)) = 0
    by_cases h1 : z.1 ∈ tsupport fun x : E × Vn E => (w (ta x) : ℂ)
    · have h2 : wc μ 0 (δ • z.2) = 0 := image_eq_zero_of_nmem_tsupport (f := fun y : E => wc μ 0 (δ • y)) fun h2 => hz ⟨h1, h2⟩
      rw [h2, zero_mul, mul_zero, mul_zero]
    · have h2 : (w (ta z.1) : ℂ) = 0 := image_eq_zero_of_nmem_tsupport (f := fun x : E × Vn E => (w (ta x) : ℂ)) h1
      rw [h2, zero_mul]
  have sw1 := integral_integral_swap (μ := μ.prod volume) (ν := μ) (f := F) (cF.integrable_of_hasCompactSupport sF)
  have e1 : ∀ x : E × Vn E, (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ∫ y, wc μ 0 (δ • y) * ex (P - x.2) y ∂μ) = ∫ y, F x y ∂μ := fun x => by
    rw [← integral_mul_left, ← integral_mul_left]
  have e2 : ∀ y : E, wc μ 0 (δ • y) * Bm μ w δ q y * ex P y = ∫ x, F x y ∂(μ.prod volume) := fun y => by
    unfold Bm
    rw [← integral_mul_left, ← integral_mul_right]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show wc μ 0 (δ • y) * ((w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ex (-x.2) y)) * ex P y = (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * (wc μ 0 (δ • y) * ex (P - x.2) y))
    rw [sub_eq_add_neg, ex_add]
    ring
  rw [integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2)]
  exact sw1

/-- 定理（重・主）：w_δ = b̂ -/
theorem sm_hat (h : Wt K δ w) (hδ : 0 < δ) (z : E × (E →L[ℝ] ℝ)) : hat μ (bm μ (cX E δ * cE E δ) w δ) z.1 z.2 = (sm μ δ w z : ℂ) := by
  obtain ⟨P, hP⟩ := dl_surj z.2
  have hz : z = ta (z.1, P) := Prod.ext rfl hP.symm
  rw [← hP, ← bT_hat, hz, sm_shift δ hδ]
  have e1 : ((∫ x : E × Vn E, kk μ (δ⁻¹ • ((z.1, P) - x)) * w (ta x) ∂(μ.prod volume) : ℝ) : ℂ)
      = (cE E δ : ℂ) * ∫ x : E × Vn E, (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (z.1 - x.1)) : ℝ) : ℂ) * ∫ y, wc μ 0 (δ • y) * ex (P - x.2) y ∂μ) ∂(μ.prod volume) := by
    have e0 : ((∫ x : E × Vn E, kk μ (δ⁻¹ • ((z.1, P) - x)) * w (ta x) ∂(μ.prod volume) : ℝ) : ℂ) = ∫ x : E × Vn E, ((kk μ (δ⁻¹ • ((z.1, P) - x)) * w (ta x) : ℝ) : ℂ) ∂(μ.prod volume) := integral_ofReal.symm
    rw [e0, ← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ((bu E (δ⁻¹ • (z.1 - x.1)) * kap μ (δ⁻¹ • (P - x.2)) * w (ta x) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul, kap_scale hδ]
    ring
  rw [Complex.ofReal_mul, e1, moll_fub h hδ, ← integral_mul_left, ← integral_mul_left]
  unfold bT bm
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ((cX E δ * cE E δ : ℝ) : ℂ) * wc μ 0 (δ • y) * Bm μ w δ z.1 y * ex P y = (cX E δ : ℂ) * ((cE E δ : ℂ) * (wc μ 0 (δ • y) * Bm μ w δ z.1 y * ex P y))
  push_cast
  ring

end CFT.Semiclassical

