/-
  積分の第二変分の一般の形（X.10-B）。

  コンパクトな空間 X の上の積分 S(t) = ∫ s(t,x)dμ で、s が「枠の空間」Fr（π : Fr → X は連続な全射）の上で
      s(t, π φ) = F(j₀(φ) + t j₁(φ) + t² j₂(φ))
  と書け、F が j₀ の値を含む開集合の上で C² のとき、
      S′(0) = ∫ DF(j₀)(j₁)、S″(0) = ∫ (D²F(j₀)(j₁,j₁) + 2DF(j₀)(j₂))
  （`param_variation`）。枠を連続に選べなくても、s が枠の選び方によらないので、s とその t についての微分は
  X の上で連続になる（`continuousOn_descend`）。
-/
import CFT.Unification.SphereDivergence
import Mathlib.Topology.Maps.Proper.Basic

namespace CFT.SphereVar -- 積分の第二変分の一般の形（X.10-B、曲率）。監査ずみの組。

open Finset MeasureTheory Metric Filter Topology

section descend

variable {X Fr : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Fr] [CompactSpace Fr] {π : Fr → X}

/-- 定理（中）：Fr の上で連続なら X の上で連続（パラメータ t つき） -/
theorem continuousOn_descend (hπ : Continuous π) (hs : Function.Surjective π) {A : Set ℝ} (hA : IsClosed A)
    {h : ℝ × X → ℝ} (hc : ContinuousOn (fun p : ℝ × Fr => h (p.1, π p.2)) (A ×ˢ Set.univ)) :
    ContinuousOn h (A ×ˢ Set.univ) := by
  have hp : IsClosedMap (Prod.map (id : ℝ → ℝ) π) := (isProperMap_id.prodMap hπ.isProperMap).isClosedMap
  rw [continuousOn_iff_isClosed] at hc ⊢
  intro C hC
  obtain ⟨u, hu, hue⟩ := hc C hC
  refine ⟨Prod.map (id : ℝ → ℝ) π '' (u ∩ A ×ˢ Set.univ), hp _ (hu.inter (hA.prod isClosed_univ)), ?_⟩
  ext ⟨t, x⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨φ, rfl⟩ := hs x
    have h3 : (t, φ) ∈ u ∩ A ×ˢ Set.univ := by
      rw [← hue]
      exact ⟨h1, h2.1, Set.mem_univ _⟩
    exact ⟨⟨(t, φ), h3, rfl⟩, h2⟩
  · rintro ⟨⟨⟨t', φ⟩, h1, h2⟩, h3⟩
    rw [← hue] at h1
    have h4 : t' = t := congrArg Prod.fst h2
    have h5 : π φ = x := congrArg Prod.snd h2
    subst h4
    subst h5
    exact ⟨h1.1, h3⟩

/-- 補題（軽）：パラメータのない形 -/
theorem continuous_descend (hπ : Continuous π) (hs : Function.Surjective π) {h : X → ℝ}
    (hc : Continuous fun φ => h (π φ)) : Continuous h := by
  have h1 := continuousOn_descend hπ hs (A := Set.univ) isClosed_univ (h := fun p : ℝ × X => h p.2)
    (hc.comp continuous_snd).continuousOn
  exact h1.comp_continuous (f := fun x : X => ((0 : ℝ), x)) (continuous_const.prod_mk continuous_id)
    fun x => ⟨Set.mem_univ _, Set.mem_univ _⟩

end descend

section variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 補題（中）：F(c(t)) の 1 階・2 階微分、c(t) = a + t b + t² d -/
theorem curve_derivs {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) (a b d : E) {t : ℝ}
    (ht : a + t • b + t ^ 2 • d ∈ U) :
    HasDerivAt (fun s : ℝ => F (a + s • b + s ^ 2 • d)) (fderiv ℝ F (a + t • b + t ^ 2 • d) (b + (2 * t) • d)) t
      ∧ HasDerivAt (fun s : ℝ => fderiv ℝ F (a + s • b + s ^ 2 • d) (b + (2 * s) • d))
          (fderiv ℝ (fderiv ℝ F) (a + t • b + t ^ 2 • d) (b + (2 * t) • d) (b + (2 * t) • d)
            + fderiv ℝ F (a + t • b + t ^ 2 • d) ((2 : ℝ) • d)) t := by
  have hc : HasDerivAt (fun s : ℝ => a + s • b + s ^ 2 • d) (b + (2 * t) • d) t := by
    have h1 := (((hasDerivAt_id t).smul_const b).const_add a).add (((hasDerivAt_id t).pow 2).smul_const d)
    refine h1.congr_deriv ?_
    simp only [id_eq, one_smul, Nat.reduceSub, pow_one, mul_one]
    push_cast
    rfl
  have hc2 : HasDerivAt (fun s : ℝ => b + (2 * s) • d) ((2 : ℝ) • d) t := by
    have h1 := (((hasDerivAt_id t).const_mul (2 : ℝ)).smul_const d).const_add b
    refine h1.congr_deriv ?_
    rw [mul_one]
  have hA : ContDiffAt ℝ 2 F (a + t • b + t ^ 2 • d) := hF.contDiffAt (hU.mem_nhds ht)
  have h1 : HasFDerivAt F (fderiv ℝ F (a + t • b + t ^ 2 • d)) (a + t • b + t ^ 2 • d) :=
    (hA.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (a + t • b + t ^ 2 • d)) (a + t • b + t ^ 2 • d) :=
    ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  exact ⟨h1.comp_hasDerivAt t hc, (h2.comp_hasDerivAt t hc).clm_apply hc2⟩

variable {X Fr : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Fr] [CompactSpace Fr] {π : Fr → X}

/-- 定理（重）：積分の第一変分と第二変分 -/
theorem param_variation (μ : Measure X) [IsFiniteMeasure μ] (hπ : Continuous π) (hs : Function.Surjective π)
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) {j0 j1 j2 : Fr → E}
    (c0 : Continuous j0) (c1 : Continuous j1) (c2 : Continuous j2) (h0 : ∀ φ, j0 φ ∈ U) {s : ℝ → X → ℝ}
    (hsF : ∀ t φ, s t (π φ) = F (j0 φ + t • j1 φ + t ^ 2 • j2 φ)) :
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ φ, j0 φ + t • j1 φ + t ^ 2 • j2 φ ∈ U) ∧
    ∃ G1 G2 : X → ℝ, Continuous G1 ∧ Continuous G2
      ∧ (∀ φ, G1 (π φ) = fderiv ℝ F (j0 φ) (j1 φ))
      ∧ (∀ φ, G2 (π φ) = fderiv ℝ (fderiv ℝ F) (j0 φ) (j1 φ) (j1 φ) + 2 * fderiv ℝ F (j0 φ) (j2 φ))
      ∧ HasDerivAt (fun t => ∫ x, s t x ∂μ) (∫ x, G1 x ∂μ) 0
      ∧ HasDerivAt (deriv fun t => ∫ x, s t x ∂μ) (∫ x, G2 x ∂μ) 0
      ∧ ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => ∫ x, s t x ∂μ) t := by
  have cc : Continuous fun p : ℝ × Fr => j0 p.2 + p.1 • j1 p.2 + p.1 ^ 2 • j2 p.2 :=
    ((c0.comp continuous_snd).add (continuous_fst.smul (c1.comp continuous_snd))).add
      ((continuous_fst.pow 2).smul (c2.comp continuous_snd))
  have cc' : Continuous fun p : ℝ × Fr => j1 p.2 + (2 * p.1) • j2 p.2 :=
    (c1.comp continuous_snd).add ((continuous_const.mul continuous_fst).smul (c2.comp continuous_snd))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ φ, j0 φ + t • j1 φ + t ^ 2 • j2 φ ∈ U := by
    have h := (isCompact_univ (X := Fr)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t φ => j0 φ + t • j1 φ + t ^ 2 • j2 φ ∈ U) (fun φ _ => by
        refine cc.continuousAt.eventually (hU.mem_nhds ?_)
        show j0 φ + (0 : ℝ) • j1 φ + (0 : ℝ) ^ 2 • j2 φ ∈ U
        have : j0 φ + (0 : ℝ) • j1 φ + (0 : ℝ) ^ 2 • j2 φ = j0 φ := by simp
        rw [this]
        exact h0 φ)
    filter_upwards [h] with t ht φ
    exact ht φ (Set.mem_univ φ)
  refine ⟨hev, ?_⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hev
  have hin : ∀ t : ℝ, |t| < δ → ∀ φ, j0 φ + t • j1 φ + t ^ 2 • j2 φ ∈ U := fun t ht =>
    hb (by rwa [Real.dist_eq, sub_zero])
  choose σ hσ using hs
  have hs' : Function.Surjective π := fun x => ⟨σ x, hσ x⟩
  -- t についての微分（枠の上）
  let f1 : ℝ → Fr → ℝ := fun t φ => fderiv ℝ F (j0 φ + t • j1 φ + t ^ 2 • j2 φ) (j1 φ + (2 * t) • j2 φ)
  let f2 : ℝ → Fr → ℝ := fun t φ =>
    fderiv ℝ (fderiv ℝ F) (j0 φ + t • j1 φ + t ^ 2 • j2 φ) (j1 φ + (2 * t) • j2 φ) (j1 φ + (2 * t) • j2 φ)
      + fderiv ℝ F (j0 φ + t • j1 φ + t ^ 2 • j2 φ) ((2 : ℝ) • j2 φ)
  have d1 : ∀ t : ℝ, |t| < δ → ∀ φ, HasDerivAt (fun r => s r (π φ)) (f1 t φ) t := by
    intro t ht φ
    have h1 := (curve_derivs hU hF (j0 φ) (j1 φ) (j2 φ) (hin t ht φ)).1
    have h2 : (fun r => s r (π φ)) = fun r => F (j0 φ + r • j1 φ + r ^ 2 • j2 φ) := funext fun r => hsF r φ
    rw [h2]
    exact h1
  have d2 : ∀ t : ℝ, |t| < δ → ∀ φ, HasDerivAt (fun r => f1 r φ) (f2 t φ) t := fun t ht φ =>
    (curve_derivs hU hF (j0 φ) (j1 φ) (j2 φ) (hin t ht φ)).2
  have hopen : ∀ t : ℝ, |t| < δ → ∀ᶠ r in 𝓝 t, |r| < δ := fun t ht =>
    ((continuous_abs : Continuous fun x : ℝ => |x|).tendsto t).eventually (gt_mem_nhds ht)
  -- 枠の選び方によらない
  have i1 : ∀ t : ℝ, |t| < δ → ∀ φ, f1 t (σ (π φ)) = f1 t φ := by
    intro t ht φ
    have h1 := d1 t ht (σ (π φ))
    rw [hσ] at h1
    exact h1.unique (d1 t ht φ)
  have i2 : ∀ t : ℝ, |t| < δ → ∀ φ, f2 t (σ (π φ)) = f2 t φ := by
    intro t ht φ
    refine (d2 t ht (σ (π φ))).unique ((d2 t ht φ).congr_of_eventuallyEq ?_)
    filter_upwards [hopen t ht] with r hr
    exact i1 r hr φ
  -- 連続性
  have cF1 : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have cF2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) U :=
    (hF.fderiv_of_isOpen (m := 1) hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hmaps : ∀ r : ℝ, r < δ → Set.MapsTo (fun p : ℝ × Fr => j0 p.2 + p.1 • j1 p.2 + p.1 ^ 2 • j2 p.2)
      (closedBall 0 r ×ˢ Set.univ) U := by
    intro r hr p hp
    refine hin p.1 ?_ p.2
    have := hp.1
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have k1 : ∀ r : ℝ, r < δ → ContinuousOn (fun p : ℝ × Fr => f1 p.1 p.2) (closedBall 0 r ×ˢ Set.univ) := fun r hr =>
    (cF1.comp cc.continuousOn (hmaps r hr)).clm_apply cc'.continuousOn
  have k2 : ∀ r : ℝ, r < δ → ContinuousOn (fun p : ℝ × Fr => f2 p.1 p.2) (closedBall 0 r ×ˢ Set.univ) := fun r hr =>
    (((cF2.comp cc.continuousOn (hmaps r hr)).clm_apply cc'.continuousOn).clm_apply cc'.continuousOn).add
      ((cF1.comp cc.continuousOn (hmaps r hr)).clm_apply
        (continuous_const.smul (c2.comp continuous_snd)).continuousOn)
  have k0 : ∀ r : ℝ, r < δ → ContinuousOn (fun p : ℝ × Fr => s p.1 (π p.2)) (closedBall 0 r ×ˢ Set.univ) := by
    intro r hr
    have h1 : ContinuousOn (fun p : ℝ × Fr => F (j0 p.2 + p.1 • j1 p.2 + p.1 ^ 2 • j2 p.2))
        (closedBall 0 r ×ˢ Set.univ) := hF.continuousOn.comp cc.continuousOn (hmaps r hr)
    exact h1.congr fun p _ => hsF p.1 p.2
  have abs_of : ∀ {r t : ℝ}, r < δ → t ∈ closedBall (0 : ℝ) r → |t| < δ := by
    intro r t hr ht
    rw [mem_closedBall, Real.dist_eq, sub_zero] at ht
    linarith
  have m0 : ∀ r : ℝ, r < δ → ContinuousOn (fun p : ℝ × X => s p.1 p.2) (closedBall 0 r ×ˢ Set.univ) := fun r hr =>
    continuousOn_descend hπ hs' isClosed_ball (k0 r hr)
  have m1 : ∀ r : ℝ, r < δ → ContinuousOn (fun p : ℝ × X => f1 p.1 (σ p.2)) (closedBall 0 r ×ˢ Set.univ) :=
    fun r hr => continuousOn_descend hπ hs' isClosed_ball
      ((k1 r hr).congr fun p hp => i1 p.1 (abs_of hr hp.1) p.2)
  have m2 : ∀ r : ℝ, r < δ → ContinuousOn (fun p : ℝ × X => f2 p.1 (σ p.2)) (closedBall 0 r ×ˢ Set.univ) :=
    fun r hr => continuousOn_descend hπ hs' isClosed_ball
      ((k2 r hr).congr fun p hp => i2 p.1 (abs_of hr hp.1) p.2)
  have slice : ∀ {h : ℝ × X → ℝ} {t : ℝ}, |t| < δ →
      (∀ r : ℝ, r < δ → ContinuousOn h (closedBall 0 r ×ˢ Set.univ)) → Continuous fun x => h (t, x) := by
    intro h t ht hh
    refine (hh |t| ht).comp_continuous (f := fun x : X => (t, x)) (continuous_const.prod_mk continuous_id) ?_
    intro x
    refine ⟨?_, Set.mem_univ _⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero]
  -- 積分記号の下での微分
  have hball : ∀ {t r : ℝ}, |t| < δ → r ∈ ball t (δ - |t|) → |r| < δ := by
    intro t r ht hr
    rw [mem_ball, Real.dist_eq] at hr
    have := abs_sub_abs_le_abs_sub r t
    linarith
  have hsub : ∀ {t : ℝ}, |t| < δ → closedBall t ((δ - |t|) / 2) ×ˢ (Set.univ : Set X)
      ⊆ closedBall 0 ((δ + |t|) / 2) ×ˢ Set.univ := by
    intro t ht p hp
    refine ⟨?_, hp.2⟩
    have h1 := hp.1
    rw [mem_closedBall, Real.dist_eq] at h1 ⊢
    have := abs_sub_abs_le_abs_sub p.1 t
    rw [sub_zero]
    linarith
  have e1 : ∀ t : ℝ, |t| < δ → HasDerivAt (fun r => ∫ x, s r x ∂μ) (∫ x, f1 t (σ x) ∂μ) t := by
    intro t ht
    refine hasDerivAt_param μ (F := s) (F' := fun r x => f1 r (σ x)) (δ := δ - |t|) (by linarith) ?_ ?_ ?_
    · intro r hr
      exact slice (h := fun p : ℝ × X => s p.1 p.2) (hball ht hr) m0
    · exact (m1 ((δ + |t|) / 2) (by linarith)).mono (hsub ht)
    · intro r hr x
      have h1 := d1 r (hball ht hr) (σ x)
      rw [hσ] at h1
      exact h1
  have h00 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have e2 : HasDerivAt (fun r => ∫ x, f1 r (σ x) ∂μ) (∫ x, f2 0 (σ x) ∂μ) 0 := by
    refine hasDerivAt_param μ (F := fun r x => f1 r (σ x)) (F' := fun r x => f2 r (σ x)) (δ := δ - |(0 : ℝ)|)
      (by linarith) ?_ ?_ ?_
    · intro r hr
      exact slice (h := fun p : ℝ × X => f1 p.1 (σ p.2)) (hball h00 hr) m1
    · exact (m2 ((δ + |(0 : ℝ)|) / 2) (by linarith)).mono (hsub h00)
    · intro r hr x
      exact d2 r (hball h00 hr) (σ x)
  have z0 : ∀ φ, j0 φ + (0 : ℝ) • j1 φ + (0 : ℝ) ^ 2 • j2 φ = j0 φ := fun φ => by simp
  have z1 : ∀ φ, j1 φ + (2 * (0 : ℝ)) • j2 φ = j1 φ := fun φ => by simp
  refine ⟨fun x => f1 0 (σ x), fun x => f2 0 (σ x), slice (h := fun p : ℝ × X => f1 p.1 (σ p.2)) h00 m1,
    slice (h := fun p : ℝ × X => f2 p.1 (σ p.2)) h00 m2, ?_, ?_, e1 0 h00, ?_,
    (hopen 0 h00).mono fun t ht => (e1 t ht).differentiableAt⟩
  · intro φ
    show f1 0 (σ (π φ)) = _
    rw [i1 0 h00]
    show fderiv ℝ F (j0 φ + (0 : ℝ) • j1 φ + (0 : ℝ) ^ 2 • j2 φ) (j1 φ + (2 * (0 : ℝ)) • j2 φ) = _
    rw [z0, z1]
  · intro φ
    show f2 0 (σ (π φ)) = _
    rw [i2 0 h00]
    show fderiv ℝ (fderiv ℝ F) (j0 φ + (0 : ℝ) • j1 φ + (0 : ℝ) ^ 2 • j2 φ) (j1 φ + (2 * (0 : ℝ)) • j2 φ)
      (j1 φ + (2 * (0 : ℝ)) • j2 φ) + fderiv ℝ F (j0 φ + (0 : ℝ) • j1 φ + (0 : ℝ) ^ 2 • j2 φ) ((2 : ℝ) • j2 φ) = _
    rw [z0, z1, _root_.map_smul, smul_eq_mul]
  · refine e2.congr_of_eventuallyEq ?_
    filter_upwards [hopen 0 h00] with t ht
    exact (e1 t ht).deriv

end variation

end CFT.SphereVar
