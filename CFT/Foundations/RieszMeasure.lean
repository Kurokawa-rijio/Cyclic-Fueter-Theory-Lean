/-
  Riesz–Markov の表現定理（局所コンパクト Hausdorff 空間）。

  C_c(X, ℝ≥0) の上の線形汎関数 Λ に対し、コンパクト集合の上で有限な測度 ν があって、Λf = ∫f dν（`riesz`）。
  内容 λ(K) = inf{Λf | f ≥ 1 on K} は Mathlib の `rieszContentAux`。ここでは正則性と、f を δ 刻みに切る評価で等式を示す。
-/
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani
import Mathlib.MeasureTheory.Integral.Lebesgue

namespace CFT.Riesz

open MeasureTheory Set Filter TopologicalSpace CompactlySupported
open scoped NNReal ENNReal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- 連続でコンパクト台の関数を C_c の元にする（定義） -/
def mk (f : X → ℝ≥0) (h : Continuous f) (h' : HasCompactSupport f) : C_c(X, ℝ≥0) := ⟨⟨f, h⟩, h'⟩

variable (Λ : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0)

/-- 補題（中）：Λ は単調 -/
theorem mono {f g : C_c(X, ℝ≥0)} (h : ∀ x, f x ≤ g x) : Λ f ≤ Λ g := by
  have cs : HasCompactSupport fun x => g x - f x := by
    refine HasCompactSupport.intro g.hasCompactSupport' fun x hx => ?_
    have : g x = 0 := image_eq_zero_of_nmem_tsupport hx
    rw [this, zero_tsub]
  have e : g = f + mk (fun x => g x - f x) (g.continuous.sub f.continuous) cs := by
    ext x
    show (g x : ℝ) = ((f x + (g x - f x) : ℝ≥0) : ℝ)
    rw [add_tsub_cancel_of_le (h x)]
  rw [e, map_add]
  exact le_self_add

variable [MeasurableSpace X] [BorelSpace X]

/-- 内容（定義） -/
noncomputable def ct : Content X where
  toFun := rieszContentAux Λ
  mono' _ _ h := rieszContentAux_mono Λ h
  sup_disjoint' _ _ h _ _ := rieszContentAux_union Λ h
  sup_le' := rieszContentAux_sup_le Λ

/-- 補題（中）：f の値が a 以上の所（定義）。コンパクト -/
def lev (f : C_c(X, ℝ≥0)) (a : ℝ≥0) : Compacts X :=
  ⟨tsupport f ∩ {x | a ≤ f x}, (f.hasCompactSupport' : IsCompact (tsupport f)).inter_right (isClosed_le continuous_const f.continuous)⟩

/-- 定理（中・主）：内容は正則 -/
theorem ct_reg : (ct Λ).ContentRegular := by
  intro K
  refine le_antisymm (le_iInf₂ fun K' h => (ct Λ).mono _ _ (h.trans interior_subset)) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h2 : 0 < ε / 2 := by positivity
  obtain ⟨f, f1, f2⟩ := exists_lt_rieszContentAux_add_pos Λ K h2
  -- η·Λf ≤ ε/2
  set η : ℝ≥0 := ε / 2 / (Λ f + 1) with hη
  have η0 : 0 < η := by positivity
  have ηb : η * Λ f ≤ ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left le_self_add (zero_le _)
  have lt1 : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 η0)
  have sub : (K : Set X) ⊆ interior (lev f (1 + η)⁻¹ : Set X) := by
    have o : IsOpen {x | (1 + η)⁻¹ < f x} := isOpen_lt continuous_const f.continuous
    refine subset_trans (fun x hx => lt_of_lt_of_le lt1 (f1 x hx)) (interior_maximal (fun x hx => ?_) o)
    exact ⟨subset_tsupport _ (ne_of_gt (lt_of_le_of_lt (zero_le _) hx)), le_of_lt (show (1 + η)⁻¹ < f x from hx)⟩
  refine (iInf₂_le (f := fun (K' : Compacts X) (_ : (K : Set X) ⊆ interior (K' : Set X)) => ct Λ K') (lev f (1 + η)⁻¹) sub).trans ?_
  have k : rieszContentAux Λ (lev f (1 + η)⁻¹) ≤ Λ ((1 + η) • f) := by
    refine rieszContentAux_le Λ fun x hx => ?_
    show 1 ≤ (1 + η) * f x
    have := mul_le_mul_of_nonneg_left hx.2 (zero_le (1 + η))
    rwa [mul_inv_cancel₀ (by positivity)] at this
  rw [map_smul, smul_eq_mul, add_mul, one_mul] at k
  have k2 : rieszContentAux Λ (lev f (1 + η)⁻¹) ≤ rieszContentAux Λ K + ε := by
    refine k.trans ((add_le_add f2.le ηb).trans (le_of_eq ?_))
    rw [add_assoc, add_halves]
  show ((rieszContentAux Λ (lev f (1 + η)⁻¹) : ℝ≥0) : ℝ≥0∞) ≤ ((rieszContentAux Λ K : ℝ≥0) : ℝ≥0∞) + ε
  exact_mod_cast k2

/-- 測度（定義） -/
noncomputable def rm : Measure X := (ct Λ).measure

theorem rm_eq (K : Compacts X) : rm Λ K = (rieszContentAux Λ K : ℝ≥0∞) := Content.measure_eq_content_of_regular _ (ct_reg Λ) K

instance : (rm Λ).Regular := Content.regular _

/-- f の j 番目の切片（定義）：min(f, (j+1)δ) − min(f, jδ) -/
noncomputable def sl (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (j : ℕ) : C_c(X, ℝ≥0) :=
  mk (fun x => min (f x) ((j + 1 : ℕ) * δ) - min (f x) (j * δ)) ((f.continuous.min continuous_const).sub (f.continuous.min continuous_const)) (by
    refine HasCompactSupport.intro f.hasCompactSupport' fun x hx => ?_
    have : f x = 0 := image_eq_zero_of_nmem_tsupport hx
    simp only [this, zero_le, min_eq_left, tsub_zero])

theorem sl_apply (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (j : ℕ) (x : X) : sl f δ j x = min (f x) ((j + 1 : ℕ) * δ) - min (f x) (j * δ) := rfl

theorem step (δ : ℝ≥0) (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0) * δ = j * δ + δ := by push_cast; ring

/-- 補題（軽）：切片は δ 以下 -/
theorem sl_le (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (j : ℕ) (x : X) : sl f δ j x ≤ δ := by
  rw [sl_apply, step, tsub_le_iff_right]
  rcases le_total (f x) (j * δ) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans le_add_self
  · rw [min_eq_right h, add_comm]; exact min_le_right _ _

/-- 補題（軽）：f ≥ (j+1)δ の所では δ -/
theorem sl_one (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (j : ℕ) {x : X} (hx : x ∈ lev f ((j + 1 : ℕ) * δ)) : sl f δ j x = δ := by
  have h : ((j + 1 : ℕ) : ℝ≥0) * δ ≤ f x := hx.2
  have h' : (j : ℝ≥0) * δ ≤ f x := by rw [step] at h; exact le_self_add.trans h
  rw [sl_apply, min_eq_right h, min_eq_right h', step, add_tsub_cancel_left]

/-- 補題（軽）：f ≥ jδ でない所では 0 -/
theorem sl_zero (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (j : ℕ) {x : X} (hx : x ∉ lev f (j * δ)) : sl f δ j x = 0 := by
  rw [sl_apply]
  by_cases h : x ∈ tsupport f
  · have h' : f x < j * δ := not_le.1 fun h2 => hx ⟨h, h2⟩
    rw [min_eq_left h'.le]
    exact tsub_eq_zero_of_le (min_le_left _ _)
  · have : f x = 0 := image_eq_zero_of_nmem_tsupport h
    simp only [this, zero_le, min_eq_left, tsub_zero]

/-- 補題（中）：Λ(切片) の評価 -/
theorem lam_sl (f : C_c(X, ℝ≥0)) {δ : ℝ≥0} (hδ : 0 < δ) (j : ℕ) :
    δ * rieszContentAux Λ (lev f ((j + 1 : ℕ) * δ)) ≤ Λ (sl f δ j) ∧ Λ (sl f δ j) ≤ δ * rieszContentAux Λ (lev f (j * δ)) := by
  constructor
  · have k : rieszContentAux Λ (lev f ((j + 1 : ℕ) * δ)) ≤ Λ (δ⁻¹ • sl f δ j) := by
      refine rieszContentAux_le Λ fun x hx => ?_
      show 1 ≤ δ⁻¹ * sl f δ j x
      rw [sl_one f δ j hx, inv_mul_cancel₀ hδ.ne']
    rw [map_smul, smul_eq_mul] at k
    have := mul_le_mul_of_nonneg_left k (zero_le δ)
    rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, g1, g2⟩ := exists_lt_rieszContentAux_add_pos Λ (lev f (j * δ)) (div_pos hε hδ)
    have k : Λ (sl f δ j) ≤ Λ (δ • g) := by
      refine mono Λ fun x => ?_
      show sl f δ j x ≤ δ * g x
      by_cases hx : x ∈ lev f (j * δ)
      · exact (sl_le f δ j x).trans (le_mul_of_one_le_right (zero_le _) (g1 x hx))
      · rw [sl_zero f δ j hx]; exact zero_le _
    rw [map_smul, smul_eq_mul] at k
    refine k.trans ((mul_le_mul_of_nonneg_left g2.le (zero_le δ)).trans (le_of_eq ?_))
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']

/-- 補題（中）：∫(切片) の評価 -/
theorem int_sl (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (j : ℕ) :
    ((δ * rieszContentAux Λ (lev f ((j + 1 : ℕ) * δ)) : ℝ≥0) : ℝ≥0∞) ≤ ∫⁻ x, sl f δ j x ∂(rm Λ) ∧
    ∫⁻ x, sl f δ j x ∂(rm Λ) ≤ ((δ * rieszContentAux Λ (lev f (j * δ)) : ℝ≥0) : ℝ≥0∞) := by
  have ms : ∀ a, MeasurableSet (lev f a : Set X) := fun a => (lev f a).isCompact.isClosed.measurableSet
  have v : ∀ a, ∫⁻ x, (lev f a : Set X).indicator (fun _ => (δ : ℝ≥0∞)) x ∂(rm Λ) = ((δ * rieszContentAux Λ (lev f a) : ℝ≥0) : ℝ≥0∞) := fun a => by
    rw [lintegral_indicator (ms a), setLIntegral_const, rm_eq, ENNReal.coe_mul]
  constructor
  · rw [← v]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ (lev f ((j + 1 : ℕ) * δ) : Set X)
    · rw [indicator_of_mem hx, sl_one f δ j hx]
    · rw [indicator_of_not_mem hx]; exact zero_le _
  · rw [← v]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ (lev f (j * δ) : Set X)
    · rw [indicator_of_mem hx]; exact ENNReal.coe_le_coe.2 (sl_le f δ j x)
    · rw [indicator_of_not_mem hx, sl_zero f δ j hx]; exact le_rfl

/-- 補題（中）：切片の和 -/
theorem sl_sum (f : C_c(X, ℝ≥0)) (δ : ℝ≥0) (n : ℕ) (x : X) : ∑ j ∈ Finset.range n, sl f δ j x = min (f x) (n * δ) := by
  have h : Monotone fun j : ℕ => min (f x) ((j : ℝ≥0) * δ) := fun a b hab =>
    min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (zero_le _))
  have := Finset.sum_range_tsub h n
  simp only [sl_apply]
  rw [this]
  simp only [Nat.cast_zero, zero_mul, zero_le, min_eq_right, tsub_zero]

/-- 定理（重・主）：∫f dν = Λf -/
theorem rm_int (f : C_c(X, ℝ≥0)) : ∫⁻ x, f x ∂(rm Λ) = Λ f := by
  set L := rieszContentAux Λ (lev f 0)
  -- δ ごとの評価
  have key : ∀ δ : ℝ≥0, 0 < δ → ∫⁻ x, f x ∂(rm Λ) ≤ ((Λ f + δ * L : ℝ≥0) : ℝ≥0∞) ∧ (Λ f : ℝ≥0∞) ≤ (∫⁻ x, f x ∂(rm Λ)) + ((δ * L : ℝ≥0) : ℝ≥0∞) := fun δ hδ => by
    obtain ⟨C, hC⟩ := f.hasCompactSupport'.isCompact.exists_bound_of_continuousOn (f := fun x => (f x : ℝ)) (NNReal.continuous_coe.comp f.continuous).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge (C.toNNReal / δ)
    have fb : ∀ x, f x ≤ n * δ := fun x => by
      by_cases hx : x ∈ tsupport f
      · have h1 := hC x hx
        rw [Real.norm_eq_abs, NNReal.abs_eq] at h1
        exact (NNReal.coe_le_coe.1 (h1.trans (Real.le_coe_toNNReal C))).trans ((div_le_iff₀ hδ).1 hn)
      · rw [image_eq_zero_of_nmem_tsupport hx]; exact zero_le _
    have e : ∀ x, ∑ j ∈ Finset.range n, sl f δ j x = f x := fun x => by rw [sl_sum, min_eq_left (fb x)]
    have eΛ : Λ f = ∑ j ∈ Finset.range n, Λ (sl f δ j) := by
      rw [← map_sum]
      congr 1
      ext x
      rw [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply, e]
    have eI : ∫⁻ x, f x ∂(rm Λ) = ∑ j ∈ Finset.range n, ∫⁻ x, sl f δ j x ∂(rm Λ) := by
      have h := lintegral_finset_sum (μ := rm Λ) (Finset.range n) (f := fun j x => ((sl f δ j x : ℝ≥0) : ℝ≥0∞)) fun j _ =>
        measurable_coe_nnreal_ennreal.comp (sl f δ j).continuous.measurable
      rw [← h]
      refine lintegral_congr fun x => ?_
      show ((f x : ℝ≥0) : ℝ≥0∞) = ∑ j ∈ Finset.range n, ((sl f δ j x : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.coe_finset_sum, e]
    set a : ℕ → ℝ≥0 := fun j => δ * rieszContentAux Λ (lev f (j * δ)) with ha
    have a0 : a 0 = δ * L := by simp only [ha, Nat.cast_zero, zero_mul]
    have up : ∑ j ∈ Finset.range n, a j ≤ ∑ j ∈ Finset.range n, a (j + 1) + δ * L := by
      rw [← a0, ← Finset.sum_range_succ']
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))
    have l1 : ∑ j ∈ Finset.range n, a (j + 1) ≤ Λ f := by rw [eΛ]; exact Finset.sum_le_sum fun j _ => (lam_sl Λ f hδ j).1
    have l2 : Λ f ≤ ∑ j ∈ Finset.range n, a j := by rw [eΛ]; exact Finset.sum_le_sum fun j _ => (lam_sl Λ f hδ j).2
    have i1 : ((∑ j ∈ Finset.range n, a (j + 1) : ℝ≥0) : ℝ≥0∞) ≤ ∫⁻ x, f x ∂(rm Λ) := by
      rw [eI, ENNReal.coe_finset_sum]; exact Finset.sum_le_sum fun j _ => (int_sl Λ f δ j).1
    have i2 : ∫⁻ x, f x ∂(rm Λ) ≤ ((∑ j ∈ Finset.range n, a j : ℝ≥0) : ℝ≥0∞) := by
      rw [eI, ENNReal.coe_finset_sum]; exact Finset.sum_le_sum fun j _ => (int_sl Λ f δ j).2
    constructor
    · exact i2.trans (ENNReal.coe_le_coe.2 (up.trans (add_le_add l1 le_rfl)))
    · refine (ENNReal.coe_le_coe.2 (l2.trans up)).trans ?_
      rw [ENNReal.coe_add]
      exact add_le_add i1 le_rfl
  have small : ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ δ * L ≤ ε := fun ε hε => ⟨ε / (L + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left le_self_add (zero_le _)⟩
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨δ, h1, h2⟩ := small ε hε
    refine (key δ h1).1.trans ?_
    rw [ENNReal.coe_add]
    exact add_le_add le_rfl (ENNReal.coe_le_coe.2 h2)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨δ, h1, h2⟩ := small ε hε
    exact (key δ h1).2.trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 h2))

/-- 定理（重・主）：Riesz–Markov -/
theorem riesz : ∃ ν : Measure X, ν.Regular ∧ ∀ f : C_c(X, ℝ≥0), ∫⁻ x, f x ∂ν = Λ f := ⟨rm Λ, inferInstance, rm_int Λ⟩

end CFT.Riesz
