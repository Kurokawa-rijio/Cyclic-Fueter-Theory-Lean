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

theorem prod_neg_inv : (μ.prod (volume : Measure (Vn E))).IsNegInvariant := ⟨by
  have h := Measure.map_prod_map μ (volume : Measure (Vn E)) measurable_neg measurable_neg
  rw [Measure.map_neg_eq_self, Measure.map_neg_eq_self] at h
  exact h.symm⟩

/-- 補題（重）：変数の取り替え -/
theorem sm_shift (δ : ℝ) (hδ : 0 < δ) (w : E × (E →L[ℝ] ℝ) → ℝ) (z : E × Vn E) :
    sm μ δ w (ta z) = cX E δ * ∫ x : E × Vn E, kk μ (δ⁻¹ • (z - x)) * w (ta x) ∂(μ.prod volume) := by
  haveI := prod_neg_inv (μ := μ)
  have h1 : sm μ δ w (ta z) = ∫ x : E × Vn E, (fun u : E × Vn E => kk μ (δ⁻¹ • u) * w (ta (z - u))) (δ • x) ∂(μ.prod volume) := by
    unfold sm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show kk μ x * w (ta z - δ • ta x) = kk μ (δ⁻¹ • δ • x) * w (ta (z - δ • x))
    rw [ta_sub, inv_smul_smul₀ hδ.ne']
  rw [h1, Measure.integral_comp_smul (μ.prod volume) (fun u : E × Vn E => kk μ (δ⁻¹ • u) * w (ta (z - u))) δ, smul_eq_mul]
  unfold cX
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
    rw [_root_.map_smul, inner_smul_left, inner_smul_right]
    rfl
  rw [h1, Measure.integral_comp_smul μ (fun y : E => wc μ 0 (δ • y) * ex P y) δ⁻¹]
  exact Complex.real_smul

theorem ex_co {α : Type} [TopologicalSpace α] {f : α → Vn E} {g : α → E} (hf : Continuous f) (hg : Continuous g) : Continuous fun a => ex (f a) (g a) := by
  have h1 : Continuous fun a => Te E (g a) := (Te E).continuous.comp hg
  have h2 : Continuous fun a => (inner (f a) (Te E (g a)) : ℝ) := hf.inner h1
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h2).mul continuous_const)

/-- 補題（中）：被積分関数（定義） -/
noncomputable def Ff (μ : Measure E) (w : E × (E →L[ℝ] ℝ) → ℝ) (δ : ℝ) (q : E) (P : Vn E) (z : (E × Vn E) × E) : ℂ :=
  (w (ta z.1) : ℂ) * (((bu E (δ⁻¹ • (q - z.1.1)) : ℝ) : ℂ) * (wc μ 0 (δ • z.2) * ex (P - z.1.2) z.2))

theorem Ff_cont (h : Wt K δ w) (q : E) (P : Vn E) : Continuous (Ff μ w δ q P) := by
  have cW : Continuous fun y : E => wc μ 0 (δ • y) := (wc_smooth (μ := μ) (P0 := 0) 0).continuous.comp (continuous_const_smul δ)
  have p1 : Continuous fun z : (E × Vn E) × E => z.1.1 := continuous_fst.comp continuous_fst
  have p2 : Continuous fun z : (E × Vn E) × E => z.1.2 := continuous_snd.comp continuous_fst
  have p3 : Continuous fun z : (E × Vn E) × E => z.2 := continuous_snd
  have a1 : Continuous fun z : (E × Vn E) × E => (w (ta z.1) : ℂ) := h.wt.1.comp continuous_fst
  have a2 : Continuous fun z : (E × Vn E) × E => ((bu E (δ⁻¹ • (q - z.1.1)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((bu E).continuous.comp ((continuous_const.sub p1).const_smul δ⁻¹))
  have a3 : Continuous fun z : (E × Vn E) × E => wc μ 0 (δ • z.2) := cW.comp p3
  have a4 : Continuous fun z : (E × Vn E) × E => ex (P - z.1.2) z.2 := ex_co (continuous_const.sub p2) p3
  exact a1.mul (a2.mul (a3.mul a4))

theorem Ff_cpt (h : Wt K δ w) (hδ : 0 < δ) (q : E) (P : Vn E) : HasCompactSupport (Ff μ w δ q P) := by
  have sW : HasCompactSupport fun y : E => wc μ 0 (δ • y) := (wc_cpt (μ := μ) (P0 := 0)).comp_smul hδ.ne'
  refine HasCompactSupport.intro (h.wt.2.isCompact.prod sW.isCompact) fun z hz => ?_
  unfold Ff
  by_cases h1 : z.1 ∈ tsupport fun x : E × Vn E => (w (ta x) : ℂ)
  · have h2 : wc μ 0 (δ • z.2) = 0 := image_eq_zero_of_nmem_tsupport (f := fun y : E => wc μ 0 (δ • y)) fun h2 => hz ⟨h1, h2⟩
    rw [h2, zero_mul, mul_zero, mul_zero]
  · have h2 : (w (ta z.1) : ℂ) = 0 := image_eq_zero_of_nmem_tsupport (f := fun x : E × Vn E => (w (ta x) : ℂ)) h1
    rw [h2, zero_mul]

/-- 定理（重）：Fubini -/
theorem moll_fub (h : Wt K δ w) (hδ : 0 < δ) (q : E) (P : Vn E) :
    ∫ x : E × Vn E, (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ∫ y, wc μ 0 (δ • y) * ex (P - x.2) y ∂μ) ∂(μ.prod volume)
      = ∫ y, wc μ 0 (δ • y) * Bm μ w δ q y * ex P y ∂μ := by
  have i : Integrable (Ff μ w δ q P) ((μ.prod volume).prod μ) := (Ff_cont h q P).integrable_of_hasCompactSupport (Ff_cpt h hδ q P)
  have sw1 := integral_integral_swap (μ := μ.prod volume) (ν := μ) (f := fun x y => Ff μ w δ q P (x, y)) i
  have e1 : ∀ x : E × Vn E, (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ∫ y, wc μ 0 (δ • y) * ex (P - x.2) y ∂μ) = ∫ y, Ff μ w δ q P (x, y) ∂μ := fun x => by
    rw [← integral_mul_left, ← integral_mul_left]
    rfl
  have e2 : ∀ y : E, wc μ 0 (δ • y) * Bm μ w δ q y * ex P y = ∫ x, Ff μ w δ q P (x, y) ∂(μ.prod volume) := fun y => by
    unfold Bm
    rw [← integral_mul_left, ← integral_mul_right]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show wc μ 0 (δ • y) * ((w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ex (-x.2) y)) * ex P y = (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * (wc μ 0 (δ • y) * ex (P - x.2) y))
    have ea : ex (P - x.2) y = ex P y * ex (-x.2) y := by rw [sub_eq_add_neg P, ex_add]
    rw [ea]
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

