/-
  VI.6 の段 7a：表現の要請 `Rep` から、自己共役な k̂ = K̂ − K₀ と D̂ が出る。

  縮小半群 W(t) の生成子を Ax = lim_{t → 0+}(x − W(t)x)/t とする（定義域は極限がある x の全体）。
  * `gen_res`：G x = ∫₀^∞ e^{−t}W(t)x dt は (1 + A)G x = x をみたす。`gen_dense`：定義域は稠密。
  * `sa_of_range`：対称・稠密で、c と c̄ について値域(B + c) = 値域(B + c̄) = H なら B は自己共役。
  * `khat_sa`・`dhat_sa`：k̂（T の生成子）と D̂ = −iħ·（V の生成子）は自己共役。V(u) = e^{−iuD̂/ħ} の向き。
  * `khat_nonneg`・`khat_inj`：k̂ ≥ 0 で核は 0。`khat_comm`：V(u) は k̂ の定義域を保ち、k̂V(u) = e^{−u}V(u)k̂。
  逆向き（自己共役な k̂、D̂ から T、V を作ること）と、無限小の交換関係から積分した形を出すことは、このファイルでは扱わない（`StoneHeadline`・`ResolventCommutator`）。
-/
import CFT.Quantum.AffineUniqueness
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Integral.FundThmCalculus

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- y = lim (x − W(t)x)/t（定義） -/
def Gen (W : ℝ → H →L[ℂ] H) (x y : H) : Prop :=
  Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (x - W t x)) (𝓝[>] 0) (𝓝 y)

theorem Gen.unique {W : ℝ → H →L[ℂ] H} {x y z : H} (a : Gen W x y) (b : Gen W x z) : y = z := tendsto_nhds_unique a b

theorem Gen.add {W : ℝ → H →L[ℂ] H} {x y x' y' : H} (a : Gen W x y) (b : Gen W x' y') : Gen W (x + x') (y + y') := by
  refine (Tendsto.add a b).congr fun t => ?_
  rw [map_add, ← smul_add]
  congr 1
  abel

theorem Gen.smul {W : ℝ → H →L[ℂ] H} {x y : H} (a : Gen W x y) (c : ℂ) : Gen W (c • x) (c • y) := by
  refine (Tendsto.const_smul a c).congr fun t => ?_
  rw [ContinuousLinearMap.map_smul, ← smul_sub, smul_comm]

theorem gen_zero (W : ℝ → H →L[ℂ] H) : Gen W 0 0 := by
  refine tendsto_const_nhds.congr fun t => ?_
  rw [map_zero, sub_zero, smul_zero]

/-- c·（W の生成子）を、部分的に定義された作用素とみたもの（定義） -/
noncomputable def genP (W : ℝ → H →L[ℂ] H) (c : ℂ) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | ∃ y, Gen W x y}
      zero_mem' := ⟨0, gen_zero W⟩
      add_mem' := fun ⟨y, a⟩ ⟨z, b⟩ => ⟨y + z, a.add b⟩
      smul_mem' := fun c _ ⟨y, a⟩ => ⟨c • y, a.smul c⟩ }
  toFun :=
    { toFun := fun x => c • Classical.choose x.2
      map_add' := fun x y => by
        rw [← smul_add]
        exact congrArg _ (Gen.unique (Classical.choose_spec (x + y).2) ((Classical.choose_spec x.2).add (Classical.choose_spec y.2)))
      map_smul' := fun d x => by
        have h := Gen.unique (Classical.choose_spec (d • x).2) ((Classical.choose_spec x.2).smul d)
        show c • Classical.choose (d • x).2 = d • c • Classical.choose x.2
        rw [h, smul_comm] }

theorem genP_eq {W : ℝ → H →L[ℂ] H} {c : ℂ} (x : (genP W c).domain) {y : H} (h : Gen W x y) : genP W c x = c • y :=
  congrArg (fun z => c • z) (Gen.unique (Classical.choose_spec x.2) h)

theorem genP_mem {W : ℝ → H →L[ℂ] H} {c : ℂ} {x y : H} (h : Gen W x y) : x ∈ (genP W c).domain := ⟨y, h⟩

theorem genP_spec {W : ℝ → H →L[ℂ] H} {c : ℂ} (x : (genP W c).domain) : ∃ y, Gen W x y ∧ genP W c x = c • y := by
  obtain ⟨y, h⟩ := x.2
  exact ⟨y, h, genP_eq x h⟩

/-- 強連続な縮小半群（定義） -/
structure Cs (W : ℝ → H →L[ℂ] H) : Prop where
  zero : ∀ x, W 0 x = x
  add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, W s (W t x) = W (s + t) x
  le : ∀ t, 0 ≤ t → ∀ x, ‖W t x‖ ≤ ‖x‖
  cont : ∀ x, ContinuousOn (fun t => W t x) (Ici 0)

section Resolvent

variable {W : ℝ → H →L[ℂ] H} (hW : Cs W)
include hW

theorem res_int (x : H) : IntegrableOn (fun t : ℝ => ((rexp (-t) : ℝ) : ℂ) • W t x) (Ioi 0) := by
  refine Integrable.mono' (exp_abs_int.mul_const ‖x‖).integrableOn ?_ ?_
  · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn).smul
      ((hW.cont x).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have t0 : (0 : ℝ) < t := ht
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos t0]
    exact mul_le_mul_of_nonneg_left (hW.le t t0.le x) (Real.exp_pos _).le

variable [CompleteSpace H]

/-- 種類：定理。G x = ∫₀^∞ e^{−t}W(t)x dt は定義域に入り、A G x = x − G x -/
theorem gen_res (x : H) : ∃ g, Gen W g (x - g) := by
  set φ : ℝ → H := fun t => ((rexp (-t) : ℝ) : ℂ) • W t x
  set ψ : ℝ → H := fun t => ((rexp (-t) : ℝ) : ℂ) • W |t| x
  have ψc : Continuous ψ :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).smul
      ((hW.cont x).comp_continuous continuous_abs fun t => abs_nonneg t)
  have φi := res_int hW x
  set g := ∫ t in Ioi (0 : ℝ), φ t
  set I : ℝ → H := fun h => ∫ t in (0 : ℝ)..h, ψ t
  have k1 : ∀ h : ℝ, 0 < h → W h g = ((rexp h : ℝ) : ℂ) • (g - I h) := fun h hh => by
    have a : W h g = ∫ t in Ioi (0 : ℝ), ((rexp h : ℝ) : ℂ) • φ (t + h) := by
      rw [show W h g = ∫ t in Ioi (0 : ℝ), W h (φ t) from (ContinuousLinearMap.integral_comp_comm (W h) φi).symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      show W h (((rexp (-t) : ℝ) : ℂ) • W t x) = ((rexp h : ℝ) : ℂ) • ((rexp (-(t + h)) : ℝ) : ℂ) • W (t + h) x
      rw [ContinuousLinearMap.map_smul, hW.add h t hh.le (le_of_lt ht), add_comm h t, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    have p : (fun t : ℝ => t + h) ⁻¹' Ioi h = Ioi 0 := by
      ext t
      simp
    have b : ∫ t in Ioi (0 : ℝ), φ (t + h) = ∫ t in Ioi h, φ t := by
      rw [← p]
      exact (measurePreserving_add_right volume h).setIntegral_preimage_emb (measurableEmbedding_addRight h) φ (Ioi h)
    have d : g = (∫ t in Ioc 0 h, φ t) + ∫ t in Ioi h, φ t := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (φi.mono_set Ioc_subset_Ioi_self)
        (φi.mono_set (Ioi_subset_Ioi hh.le)), Ioc_union_Ioi_eq_Ioi hh.le]
    have e : I h = ∫ t in Ioc 0 h, φ t := by
      show ∫ t in (0 : ℝ)..h, ψ t = _
      rw [intervalIntegral.integral_of_le hh.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      show ((rexp (-t) : ℝ) : ℂ) • W |t| x = _
      rw [abs_of_pos ht.1]
    rw [a, integral_smul, b, e]
    congr 1
    exact eq_sub_of_add_eq' d.symm
  refine ⟨g, ?_⟩
  have l1 : Tendsto (fun h : ℝ => ((h⁻¹ * (1 - rexp h) : ℝ) : ℂ) • g) (𝓝[>] 0) (𝓝 (((-1 : ℝ) : ℂ) • g)) := by
    have q := (Real.hasDerivAt_exp 0).neg.tendsto_slope_zero_right
    rw [Real.exp_zero] at q
    refine ((Complex.continuous_ofReal.tendsto (-1)).comp (q.congr fun h => ?_)).smul_const g
    rw [smul_eq_mul, zero_add]
    ring
  have l2 : Tendsto (fun h : ℝ => ((rexp h : ℝ) : ℂ) • ((h⁻¹ : ℝ) : ℂ) • I h) (𝓝[>] 0) (𝓝 ((1 : ℂ) • x)) := by
    have q := (ψc.integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope_zero_right
    have z : ψ 0 = x := by
      show ((rexp (-0) : ℝ) : ℂ) • W |0| x = x
      rw [neg_zero, Real.exp_zero, abs_zero, hW.zero, Complex.ofReal_one, one_smul]
    rw [z] at q
    have q' : Tendsto (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) • I h) (𝓝[>] 0) (𝓝 x) := by
      refine q.congr fun h => ?_
      rw [intervalIntegral.integral_same, sub_zero, zero_add]
      exact (Complex.coe_smul _ _).symm
    have e : Tendsto (fun h : ℝ => ((rexp h : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have c := (Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0
      rw [Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at c
      exact c.mono_left nhdsWithin_le_nhds
    exact e.smul q'
  have l := l1.add l2
  rw [show ((-1 : ℝ) : ℂ) • g + (1 : ℂ) • x = x - g by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, one_smul, neg_add_eq_sub]] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [k1 h hh]
  simp only [smul_sub, smul_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, sub_smul]
  rw [mul_comm ((rexp h : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ)]
  abel

omit [CompleteSpace H] in
/-- 定義域は W で不変 -/
theorem gen_inv {x y : H} (h : Gen W x y) {s : ℝ} (hs : 0 ≤ s) : Gen W (W s x) (W s y) := by
  refine (((W s).continuous.tendsto y).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) ≤ t := le_of_lt ht
  show W s (((t⁻¹ : ℝ) : ℂ) • (x - W t x)) = _
  rw [ContinuousLinearMap.map_smul, map_sub, hW.add s t hs t0, hW.add t s t0 hs, add_comm s t]

/-- 種類：定理。生成子の定義域は稠密 -/
theorem gen_dense (c : ℂ) : Dense ((genP W c).domain : Set H) := fun x => by
  obtain ⟨g, hg⟩ := gen_res hW x
  set D := (genP W c).domain
  have gD : g ∈ D := ⟨_, hg⟩
  have a : x - g ∈ D.topologicalClosure := by
    refine mem_closure_of_tendsto hg ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact D.smul_mem _ (D.sub_mem gD ⟨_, gen_inv hW hg (le_of_lt ht)⟩)
  have b := D.topologicalClosure.add_mem a (D.le_topologicalClosure gD)
  rw [sub_add_cancel] at b
  exact b

/-- 値域(A + 1) = H -/
theorem gen_range (z : H) : ∃ x y, Gen W x y ∧ y + x = z := by
  obtain ⟨g, hg⟩ := gen_res hW z
  exact ⟨g, z - g, hg, sub_add_cancel z g⟩

end Resolvent

/-- 随伴の関係は生成子に伝わる -/
theorem gen_adj {W W' : ℝ → H →L[ℂ] H} (h : ∀ t, 0 < t → ∀ x y, (inner (W t x) y : ℂ) = inner x (W' t y)) {x y a b : H}
    (hx : Gen W x a) (hy : Gen W' y b) : (inner a y : ℂ) = inner x b := by
  have l1 : Tendsto (fun t : ℝ => (inner (((t⁻¹ : ℝ) : ℂ) • (x - W t x)) y : ℂ)) (𝓝[>] 0) (𝓝 (inner a y)) :=
    Tendsto.inner hx tendsto_const_nhds
  have l2 : Tendsto (fun t : ℝ => (inner x (((t⁻¹ : ℝ) : ℂ) • (y - W' t y)) : ℂ)) (𝓝[>] 0) (𝓝 (inner x b)) :=
    Tendsto.inner tendsto_const_nhds hy
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, h t ht, Complex.conj_ofReal]

/-- 種類：定理。対称・稠密で、値域(B + c) = 値域(B + c̄) = H なら自己共役 -/
theorem sa_of_range [CompleteSpace H] {B : H →ₗ.[ℂ] H} (d : Dense (B.domain : Set H))
    (sym : ∀ x y : B.domain, (inner (B x) (y : H) : ℂ) = inner (x : H) (B y)) (c : ℂ)
    (r1 : ∀ z, ∃ x : B.domain, B x + c • (x : H) = z) (r2 : ∀ z, ∃ x : B.domain, B x + (starRingEnd ℂ) c • (x : H) = z) :
    IsSelfAdjoint B := by
  rw [LinearPMap.isSelfAdjoint_def]
  have le : B ≤ B.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint d fun x y => sym x y
  refine (LinearPMap.eq_of_le_of_domain_eq le (le_antisymm le.1 fun y hy => ?_)).symm
  obtain ⟨x, hx⟩ := r1 (B.adjoint ⟨y, hy⟩ + c • y)
  have z : y - x = 0 := by
    refine ext_inner_right ℂ fun w => ?_
    obtain ⟨v, rfl⟩ := r2 w
    have a : (inner (B.adjoint ⟨y, hy⟩) (v : H) : ℂ) = inner y (B v) := LinearPMap.adjoint_isFormalAdjoint d ⟨y, hy⟩ v
    have b := congrArg (fun q => (inner q (v : H) : ℂ)) hx
    simp only [inner_add_left, inner_smul_left] at b
    rw [sym, a] at b
    rw [inner_zero_left, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination -b
  rw [sub_eq_zero.mp z]
  exact x.2

/-! ### k̂ と D̂ -/

variable (R : Rep H)

theorem cs_T : Cs R.T where
  zero := fun x => by rw [R.T_zero]; rfl
  add := fun s t hs ht x => T_mul_apply R hs ht x
  le := R.T_le
  cont := R.T_cont

theorem V_zero_apply (x : H) : R.V 0 x = x := by rw [R.V_zero]; rfl

theorem cs_V : Cs R.V where
  zero := V_zero_apply R
  add := fun s t _ _ x => V_mul_apply R s t x
  le := fun t _ x => (R.V_norm t x).le
  cont := fun x => (R.V_cont x).continuousOn

theorem cs_Vn : Cs fun t => R.V (-t) where
  zero := fun x => by rw [neg_zero, V_zero_apply]
  add := fun s t _ _ x => by rw [V_mul_apply, neg_add]
  le := fun t _ x => (R.V_norm (-t) x).le
  cont := fun x => ((R.V_cont x).comp continuous_neg).continuousOn

/-- V(−t) の生成子は、V(t) の生成子の −1 倍 -/
theorem gen_rev {σ : ℝ} {x y : H} (h : Gen (fun t => R.V (σ * t)) x y) : Gen (fun t => R.V (-σ * t)) x (-y) := by
  have c : Tendsto (fun t : ℝ => R.V (-σ * t) y) (𝓝[>] 0) (𝓝 y) := by
    have k := ((R.V_cont y).comp (continuous_const.mul continuous_id : Continuous fun t : ℝ => -σ * t)).tendsto 0
    simp only [Function.comp_apply, mul_zero, id_eq, V_zero_apply] at k
    exact k.mono_left nhdsWithin_le_nhds
  have a : Tendsto (fun t : ℝ => R.V (-σ * t) (((t⁻¹ : ℝ) : ℂ) • (x - R.V (σ * t) x))) (𝓝[>] 0) (𝓝 y) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have s := (tendsto_iff_norm_sub_tendsto_zero.mp h).add (tendsto_iff_norm_sub_tendsto_zero.mp c)
    rw [add_zero] at s
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) s
    set q := ((t⁻¹ : ℝ) : ℂ) • (x - R.V (σ * t) x)
    calc ‖R.V (-σ * t) q - y‖ = ‖R.V (-σ * t) (q - y) + (R.V (-σ * t) y - y)‖ := by
          rw [map_sub]
          congr 1
          abel
      _ ≤ ‖R.V (-σ * t) (q - y)‖ + ‖R.V (-σ * t) y - y‖ := norm_add_le _ _
      _ = ‖q - y‖ + ‖R.V (-σ * t) y - y‖ := by rw [R.V_norm]
  refine a.neg.congr fun t => ?_
  show -(R.V (-σ * t) (((t⁻¹ : ℝ) : ℂ) • (x - R.V (σ * t) x))) = ((t⁻¹ : ℝ) : ℂ) • (x - R.V (-σ * t) x)
  rw [ContinuousLinearMap.map_smul, map_sub, V_mul_apply, neg_mul, neg_add_cancel, V_zero_apply, ← smul_neg, neg_sub]

theorem gen_V_neg {x y : H} : Gen R.V x y ↔ Gen (fun t => R.V (-t)) x (-y) := by
  have a := @gen_rev H _ _ R 1 x y
  have b := @gen_rev H _ _ R (-1) x (-y)
  simp only [one_mul, neg_mul, neg_neg] at a b
  exact ⟨a, b⟩

/-- k̂ = K̂ − K₀：T(t) = e^{−tk̂} の生成子（定義） -/
noncomputable def khat : H →ₗ.[ℂ] H := genP R.T 1

/-- D̂：V(u) = e^{−iuD̂/ħ} となる向き、D̂x = iħ·(d/du)V(u)x|₀（定義） -/
noncomputable def dhat (hb : ℝ) : H →ₗ.[ℂ] H := genP R.V (-(Complex.I * hb))

theorem khat_eq {x y : H} (h : Gen R.T x y) (m : x ∈ (khat R).domain) : khat R ⟨x, m⟩ = y :=
  (genP_eq (c := 1) ⟨x, m⟩ h).trans (one_smul ℂ y)

theorem khat_spec (x : (khat R).domain) : ∃ y, Gen R.T x y ∧ khat R x = y := by
  obtain ⟨y, h⟩ := x.2
  exact ⟨y, h, khat_eq R h x.2⟩

theorem dhat_eq {hb : ℝ} {x y : H} (h : Gen R.V x y) (m : x ∈ (dhat R hb).domain) : dhat R hb ⟨x, m⟩ = (-(Complex.I * hb)) • y :=
  genP_eq (c := -(Complex.I * hb)) ⟨x, m⟩ h

theorem dhat_spec {hb : ℝ} (x : (dhat R hb).domain) : ∃ y, Gen R.V x y ∧ dhat R hb x = (-(Complex.I * hb)) • y := by
  obtain ⟨y, h⟩ := x.2
  exact ⟨y, h, dhat_eq R h x.2⟩

/-- 種類：定理。k̂ は自己共役 -/
theorem khat_sa [CompleteSpace H] : IsSelfAdjoint (khat R) := by
  have r : ∀ z, ∃ x : (khat R).domain, khat R x + (1 : ℂ) • (x : H) = z := fun z => by
    obtain ⟨x, y, h, e⟩ := gen_range (cs_T R) z
    refine ⟨⟨x, genP_mem h⟩, ?_⟩
    rw [khat_eq R h, one_smul]
    exact e
  refine sa_of_range (gen_dense (cs_T R) 1) (fun x y => ?_) 1 r (by rw [map_one]; exact r)
  obtain ⟨a, ha, ea⟩ := khat_spec R x
  obtain ⟨b, hb, eb⟩ := khat_spec R y
  rw [ea, eb]
  exact gen_adj (fun t ht => R.T_symm t ht.le) ha hb

/-- 種類：定理。D̂ は自己共役 -/
theorem dhat_sa [CompleteSpace H] {hb : ℝ} (h0 : hb ≠ 0) : IsSelfAdjoint (dhat R hb) := by
  have c0 : Complex.I * (hb : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0)
  refine sa_of_range (gen_dense (cs_V R) _) (fun x y => ?_) (-(Complex.I * hb)) (fun z => ?_) fun z => ?_
  · obtain ⟨a, ha, ea⟩ := dhat_spec R x
    obtain ⟨b, hb', eb⟩ := dhat_spec R y
    have k := gen_adj (fun t _ x y => V_adj R t x y) ha ((gen_V_neg R).mp hb')
    rw [ea, eb, inner_smul_left, inner_smul_right, k, inner_neg_right, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  · obtain ⟨x, y, h, e⟩ := gen_range (cs_V R) ((-(Complex.I * hb))⁻¹ • z)
    refine ⟨⟨x, genP_mem h⟩, ?_⟩
    rw [dhat_eq R h]
    show -(Complex.I * hb) • y + -(Complex.I * hb) • x = z
    rw [← smul_add, e, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr c0), one_smul]
  · obtain ⟨x, y, h, e⟩ := gen_range (cs_Vn R) ((Complex.I * hb)⁻¹ • z)
    have h' : Gen R.V x (-y) := (gen_V_neg R).mpr (by rw [neg_neg]; exact h)
    refine ⟨⟨x, genP_mem h'⟩, ?_⟩
    rw [dhat_eq R h', map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    show -(Complex.I * hb) • (-y) + (Complex.I * hb) • x = z
    rw [neg_smul_neg, ← smul_add, e, smul_smul, mul_inv_cancel₀ c0, one_smul]

/-- 種類：定理。k̂ ≥ 0 -/
theorem khat_nonneg (x : (khat R).domain) : 0 ≤ RCLike.re (inner (x : H) (khat R x) : ℂ) := by
  obtain ⟨y, h, e⟩ := khat_spec R x
  rw [e]
  have l : Tendsto (fun t : ℝ => RCLike.re (inner (x : H) (((t⁻¹ : ℝ) : ℂ) • ((x : H) - R.T t x)) : ℂ)) (𝓝[>] 0) (𝓝 (RCLike.re (inner (x : H) y : ℂ))) :=
    (RCLike.continuous_re.tendsto _).comp (Tendsto.inner tendsto_const_nhds h)
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) < t := ht
  have a : RCLike.re (inner (x : H) (R.T t x) : ℂ) ≤ ‖(x : H)‖ * ‖(x : H)‖ :=
    (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (R.T_le t t0.le x) (norm_nonneg _))
  have b : RCLike.re (inner (x : H) (x : H) : ℂ) = ‖(x : H)‖ * ‖(x : H)‖ := inner_self_eq_norm_mul_norm (x : H)
  rw [inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re]
  rw [RCLike.re_to_complex] at a b
  exact mul_nonneg (inv_pos.mpr t0).le (by linarith)

/-- k̂x = 0 なら x = 0 -/
theorem gen_T_zero {x : H} (h : Gen R.T x 0) : x = 0 := by
  have st : ∀ (r : ℝ), 0 ≤ r → ∀ n : ℕ, ‖x - R.T (n * r) x‖ ≤ n * ‖x - R.T r x‖ := fun r hr n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, zero_mul, R.T_zero, ContinuousLinearMap.one_apply, sub_self, norm_zero]
    | succ n ih =>
      have nr : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hr
      have e : x - R.T ((n + 1 : ℕ) * r) x = (x - R.T (n * r) x) + R.T (n * r) (x - R.T r x) := by
        rw [map_sub, T_mul_apply R nr hr, show ((n + 1 : ℕ) : ℝ) * r = n * r + r by push_cast; ring]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have b := R.T_le _ nr (x - R.T r x)
      push_cast
      linarith
  have fix : ∀ s : ℝ, 0 < s → R.T s x = x := fun s hs => by
    have q : Tendsto (fun n : ℕ => s / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => div_pos hs (Nat.cast_add_one_pos n)⟩
      have k := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul s
      rw [mul_zero] at k
      exact k.congr fun n => by rw [mul_one_div]
    have k := ((h.comp q).norm).const_mul s
    rw [norm_zero, mul_zero] at k
    have z : ‖x - R.T s x‖ ≤ 0 := by
      refine ge_of_tendsto' k fun n => ?_
      have np : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have b := st (s / ((n : ℝ) + 1)) (div_pos hs np).le (n + 1)
      push_cast at b
      rw [mul_div_cancel₀ s np.ne'] at b
      refine b.trans_eq ?_
      show _ = s * ‖(((s / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) • (x - R.T (s / ((n : ℝ) + 1)) x)‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (div_pos hs np)).le, inv_div, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp z)).symm
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (R.T_lim x)
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (fix s hs).symm

/-- 種類：定理。k̂ の核は 0（≥ 0 と合わせて K̂ − K₀ > 0） -/
theorem khat_inj (x : (khat R).domain) (h : khat R x = 0) : (x : H) = 0 := by
  obtain ⟨y, g, e⟩ := khat_spec R x
  rw [show y = 0 from e.symm.trans h] at g
  exact gen_T_zero R g

/-- k̂V(u) = e^{−u}V(u)k̂（生成子の形） -/
theorem gen_T_V {x y : H} (h : Gen R.T x y) (u : ℝ) : Gen R.T (R.V u x) (((rexp (-u) : ℝ) : ℂ) • R.V u y) := by
  have e := Real.exp_pos (-u)
  have q : Tendsto (fun t : ℝ => rexp (-u) * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have c : Tendsto (fun t : ℝ => rexp (-u) * t) (𝓝 0) (𝓝 (rexp (-u) * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at c
      exact c.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos e ht
  refine ((((R.V u).continuous.tendsto y).comp (h.comp q)).const_smul ((rexp (-u) : ℝ) : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) < t := ht
  show ((rexp (-u) : ℝ) : ℂ) • R.V u ((((rexp (-u) * t)⁻¹ : ℝ) : ℂ) • (x - R.T (rexp (-u) * t) x)) = _
  rw [ContinuousLinearMap.map_smul, map_sub, T_V R u t0.le, smul_smul, ← Complex.ofReal_mul]
  congr 3
  field_simp

/-- 種類：定理。V(u) は k̂ の定義域を保ち、k̂V(u)x = e^{−u}V(u)k̂x -/
theorem khat_comm (u : ℝ) (x : (khat R).domain) :
    ∃ m : R.V u (x : H) ∈ (khat R).domain, khat R ⟨R.V u x, m⟩ = ((rexp (-u) : ℝ) : ℂ) • R.V u (khat R x) := by
  obtain ⟨y, h, e⟩ := khat_spec R x
  have g := gen_T_V R h u
  rw [e]
  exact ⟨genP_mem g, khat_eq R g _⟩

end CFT.PhysInner
