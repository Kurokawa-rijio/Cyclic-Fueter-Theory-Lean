/-
  VI.6：可閉でない絡作用素では、内積は一意でない（反例）。

  標準の表現 S（L²(ℝ, du)、k = e^u）で
    𝒟₁ = { ある M について u > M でほとんどいたるところ 0 }、 𝒟₂ = { 実解析的な関数で代表できるもの }
  はどちらも T(t)、V(w) で不変で、一致の定理から 𝒟₁ ∩ 𝒟₂ = 0。J(f₁ + f₂) = f₁ + 2f₂ は稠密な定義域 𝒟₁ + 𝒟₂ の上の単射な絡作用素だが、
  ⟨Jx, Jy⟩ は ⟨x, y⟩ の定数倍ではない。`closable_intertwiner` から、この J は可閉でない（`nonclosable_example`）。
-/
import CFT.Quantum.ClosedIntertwiner
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-- u の大きい所で 0 の元（定義） -/
noncomputable def D1 : Submodule ℂ L2R where
  carrier := {f | ∃ M : ℝ, ∀ᵐ u : ℝ, M < u → f u = 0}
  zero_mem' := ⟨0, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h _
    rw [h]
    rfl⟩
  add_mem' := by
    rintro f g ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, ?_⟩
    filter_upwards [hM, hN, Lp.coeFn_add f g] with u h1 h2 h3 hu
    rw [h3, Pi.add_apply, h1 ((le_max_left _ _).trans_lt hu), h2 ((le_max_right _ _).trans_lt hu), add_zero]
  smul_mem' := by
    rintro c f ⟨M, hM⟩
    refine ⟨M, ?_⟩
    filter_upwards [hM, Lp.coeFn_smul c f] with u h1 h2 hu
    rw [h2, Pi.smul_apply, h1 hu, smul_zero]

/-- 実解析的な代表をもつ元（定義） -/
noncomputable def D2 : Submodule ℂ L2R where
  carrier := {f | ∃ g : ℝ → ℂ, (∀ u, AnalyticAt ℝ g u) ∧ f =ᵐ[volume] g}
  zero_mem' := ⟨0, fun _ => analyticAt_const, Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := by
    rintro f g ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
    refine ⟨fun u => a u + b u, fun u => (ha u).add (hb u), ?_⟩
    filter_upwards [h1, h2, Lp.coeFn_add f g] with u k1 k2 k3
    rw [k3, Pi.add_apply, k1, k2]
  smul_mem' := by
    rintro c f ⟨a, ha, h1⟩
    refine ⟨fun u => c * a u, fun u => analyticAt_const.mul (ha u), ?_⟩
    filter_upwards [h1, Lp.coeFn_smul c f] with u k1 k3
    rw [k3, Pi.smul_apply, k1, smul_eq_mul]

theorem D1_T (t : ℝ) {f : L2R} (h : f ∈ D1) : S.T t f ∈ D1 := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  filter_upwards [hM, mulL_coe (em t) f] with u h1 h2 hu
  show mulL (em t) f u = 0
  rw [h2, h1 hu, mul_zero]

theorem D1_V (w : ℝ) {f : L2R} (h : f ∈ D1) : S.V w f ∈ D1 := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M - w, ?_⟩
  filter_upwards [ae_shift hM w, tr_coe w f] with u h1 h2 hu
  show tr w f u = 0
  rw [h2, h1 (by linarith)]

theorem em_an (t u : ℝ) : AnalyticAt ℝ (em t).1 u :=
  (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_const.mul analyticAt_rexp).neg.rexp)

theorem D2_T (t : ℝ) {f : L2R} (h : f ∈ D2) : S.T t f ∈ D2 := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨fun u => (em t).1 u * g u, fun u => (em_an t u).mul (hg u), ?_⟩
  filter_upwards [e, mulL_coe (em t) f] with u h1 h2
  show mulL (em t) f u = _
  rw [h2, h1]

theorem D2_V (w : ℝ) {f : L2R} (h : f ∈ D2) : S.V w f ∈ D2 := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨fun u => g (u + w), fun u => (hg (u + w)).comp (f := fun u : ℝ => u + w) (analyticAt_id.add analyticAt_const), ?_⟩
  filter_upwards [ae_shift e w, tr_coe w f] with u h1 h2
  show tr w f u = _
  rw [h2, h1]

/-- 補題（中）：一致の定理から 𝒟₁ ∩ 𝒟₂ = 0 -/
theorem D12 {f : L2R} (h : f ∈ D1) (k : f ∈ D2) : f = 0 := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨g, hg, e⟩ := k
  have gc : Continuous g := continuous_iff_continuousAt.2 fun u => (hg u).continuousAt
  have z : EqOn g (fun _ => 0) (Ioi M) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioi gc.continuousOn continuousOn_const
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [hM, e] with u h1 h2 hu
    rw [← h2, h1 hu]
  have an : AnalyticOnNhd ℝ g univ := fun u _ => hg u
  have g0 : g = fun _ => 0 := an.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := M + 1) (by
    filter_upwards [isOpen_Ioi.mem_nhds (show M + 1 ∈ Ioi M from lt_add_one M)] with u hu using z hu)
  refine Lp.ext ?_
  filter_upwards [e, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h1 h2
  rw [h1, h2, g0]
  rfl

theorem D1_ne : ∃ f ∈ D1, f ≠ 0 := by
  refine ⟨indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ), ⟨1, ?_⟩, fun h => ?_⟩
  · filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℂ)) (μ := volume)] with u h hu
    rw [h, indicator_of_not_mem fun k => absurd k.2 (not_le.2 hu)]
  · have n := congrArg norm h
    rw [norm_indicatorConstLp two_ne_zero ENNReal.two_ne_top, norm_zero] at n
    simp at n

theorem D2_ne : ∃ f ∈ D2, f ≠ 0 := by
  have an : ∀ u : ℝ, AnalyticAt ℝ (fun u : ℝ => ((rexp (-(u * u)) : ℝ) : ℂ)) u := fun u =>
    (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_id.mul analyticAt_id).neg.rexp)
  have gc : Continuous fun u : ℝ => ((rexp (-(u * u)) : ℝ) : ℂ) := continuous_iff_continuousAt.2 fun u => (an u).continuousAt
  have m : Memℒp (fun u : ℝ => ((rexp (-(u * u)) : ℝ) : ℂ)) 2 volume := by
    refine (memℒp_two_iff_integrable_sq_norm gc.aestronglyMeasurable).2 ((integrable_exp_neg_mul_sq (b := 2) two_pos).congr ?_)
    refine Eventually.of_forall fun u => ?_
    show rexp (-2 * u ^ 2) = ‖((rexp (-(u * u)) : ℝ) : ℂ)‖ ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨m.toLp _, ⟨_, an, m.coeFn_toLp⟩, fun h => ?_⟩
  have a : (fun u : ℝ => ((rexp (-(u * u)) : ℝ) : ℂ)) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [m.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h1 h2
    rw [← h1, h, h2]
    rfl
  have b := congrFun ((gc.ae_eq_iff_eq volume continuous_const).1 a) 0
  exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' b

/-- J(f₁ + f₂) = f₁ + 2f₂（定義） -/
noncomputable def J12 : L2R →ₗ.[ℂ] L2R :=
  LinearPMap.sup ⟨D1, D1.subtype⟩ ⟨D2, (2 : ℂ) • D2.subtype⟩ fun x y h => by
    have hx : (x : L2R) = 0 := D12 x.2 (h ▸ y.2)
    have hy : (y : L2R) = 0 := h.symm.trans hx
    show (x : L2R) = (2 : ℂ) • (y : L2R)
    rw [hx, hy, smul_zero]

theorem J12_dom : J12.domain = D1 ⊔ D2 := rfl

theorem J12_eq {a b : L2R} (ha : a ∈ D1) (hb : b ∈ D2) (m : a + b ∈ J12.domain) : J12 ⟨a + b, m⟩ = a + (2 : ℂ) • b :=
  LinearPMap.sup_apply _ ⟨a, ha⟩ ⟨b, hb⟩ ⟨a + b, m⟩ rfl

theorem J12_split (x : J12.domain) : ∃ a ∈ D1, ∃ b ∈ D2, ∃ m : a + b ∈ J12.domain, x = ⟨a + b, m⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (J12_dom ▸ hx)
  exact ⟨a, ha, b, hb, hx, rfl⟩

theorem J12_int : Intertw S S J12 := by
  have g : ∀ B : L2R →L[ℂ] L2R, (∀ f ∈ D1, B f ∈ D1) → (∀ f ∈ D2, B f ∈ D2) → ∀ x : J12.domain, ∃ m : B x ∈ J12.domain, J12 ⟨B x, m⟩ = B (J12 x) := by
    intro B h1 h2 x
    obtain ⟨a, ha, b, hb, m, rfl⟩ := J12_split x
    have m' : B a + B b ∈ J12.domain := Submodule.add_mem_sup (h1 a ha) (h2 b hb)
    have e : B (a + b) = B a + B b := map_add B a b
    have k : ∀ y (hy : y = B a + B b) (n : y ∈ J12.domain), J12 ⟨y, n⟩ = B a + (2 : ℂ) • B b := by
      rintro y rfl n
      exact J12_eq (h1 a ha) (h2 b hb) n
    refine ⟨e ▸ m', ?_⟩
    rw [k _ e, J12_eq ha hb, map_add, ContinuousLinearMap.map_smul]
  exact ⟨fun t _ => g _ (fun _ h => D1_T t h) fun _ h => D2_T t h, fun u => g _ (fun _ h => D1_V u h) fun _ h => D2_V u h⟩

theorem J12_noc : ¬∃ c : ℝ, ∀ x y : J12.domain, (inner (J12 x) (J12 y) : ℂ) = c * inner (x : L2R) (y : L2R) := by
  rintro ⟨c, h⟩
  obtain ⟨a, ha, a0⟩ := D1_ne
  obtain ⟨b, hb, b0⟩ := D2_ne
  have ma : a + 0 ∈ J12.domain := Submodule.add_mem_sup ha D2.zero_mem
  have mb : 0 + b ∈ J12.domain := Submodule.add_mem_sup D1.zero_mem hb
  have ka := h ⟨a + 0, ma⟩ ⟨a + 0, ma⟩
  have kb := h ⟨0 + b, mb⟩ ⟨0 + b, mb⟩
  rw [J12_eq ha D2.zero_mem] at ka
  rw [J12_eq D1.zero_mem hb] at kb
  simp only [smul_zero, add_zero, zero_add, inner_smul_left, inner_smul_right, map_ofNat] at ka kb
  have ia : (inner a a : ℂ) ≠ 0 := fun k => a0 (inner_self_eq_zero.1 k)
  have ib : (inner b b : ℂ) ≠ 0 := fun k => b0 (inner_self_eq_zero.1 k)
  have c1 : (c : ℂ) = 1 := mul_right_cancel₀ ia (by rw [one_mul]; exact ka.symm)
  have c4 : (c : ℂ) = 4 := mul_right_cancel₀ ib (by rw [← kb]; ring)
  rw [c1] at c4
  norm_num at c4

/-- 定理（重・主、反例）：稠密な定義域の上の単射な絡作用素で、内積を定数倍しないものがある。だから可閉の仮定は外せない -/
theorem nonclosable_example : ∃ J : L2R →ₗ.[ℂ] L2R, Dense (J.domain : Set L2R) ∧ Intertw S S J ∧ (∀ x : J.domain, J x = 0 → x = 0) ∧
    (¬∃ c : ℝ, ∀ x y : J.domain, (inner (J x) (J y) : ℂ) = c * inner (x : L2R) (y : L2R)) ∧ ¬J.IsClosable := by
  have ne : ∃ x : J12.domain, J12 x ≠ 0 := by
    obtain ⟨a, ha, a0⟩ := D1_ne
    refine ⟨⟨a + 0, Submodule.add_mem_sup ha D2.zero_mem⟩, ?_⟩
    rw [J12_eq ha D2.zero_mem, smul_zero, add_zero]
    exact a0
  refine ⟨J12, ?_, J12_int, fun x hx => ?_, J12_noc, fun hc => ?_⟩
  · have cl : ∀ B : L2R →L[ℂ] L2R, (∀ x : J12.domain, B x ∈ J12.domain) → ∀ x ∈ J12.domain.topologicalClosure, B x ∈ J12.domain.topologicalClosure :=
      fun B hB x hx => MapsTo.closure (s := (J12.domain : Set L2R)) (t := (J12.domain : Set L2R)) (fun y hy => hB ⟨y, hy⟩) B.continuous hx
    rcases S_irred J12.domain.topologicalClosure J12.domain.isClosed_topologicalClosure
      (fun t ht => cl _ fun x => (J12_int.T t ht x).choose) (fun u => cl _ fun x => (J12_int.V u x).choose) with h | h
    · exfalso
      obtain ⟨a, ha, a0⟩ := D1_ne
      have m : a ∈ J12.domain.topologicalClosure := J12.domain.le_topologicalClosure (Submodule.mem_sup_left ha)
      rw [h] at m
      exact a0 ((Submodule.mem_bot ℂ).1 m)
    · exact Submodule.dense_iff_topologicalClosure_eq_top.2 h
  · obtain ⟨a, ha, b, hb, m, rfl⟩ := J12_split x
    rw [J12_eq ha hb] at hx
    have b2 : (2 : ℂ) • b ∈ D1 := by
      rw [← neg_eq_of_add_eq_zero_right hx]
      exact D1.neg_mem ha
    have b0 : (2 : ℂ) • b = 0 := D12 b2 (D2.smul_mem _ hb)
    have b0' : b = 0 := (smul_eq_zero.1 b0).resolve_left two_ne_zero
    rw [b0, add_zero] at hx
    refine Subtype.ext ?_
    show a + b = 0
    rw [hx, b0', add_zero]
  · obtain ⟨-, c, -, h⟩ := closable_intertwiner S_irred hc J12_int ne
    exact J12_noc ⟨c, h⟩

/-! ### 仮定をみたす例：J = 恒等写像 -/

/-- 恒等写像（定義） -/
noncomputable def J1 : L2R →ₗ.[ℂ] L2R := ⟨⊤, (⊤ : Submodule ℂ L2R).subtype⟩

theorem J1_closed : J1.IsClosed := by
  have e : (J1.graph : Set (L2R × L2R)) = {p | p.1 = p.2} := by
    ext p
    constructor
    · intro h
      obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 h
      exact h1.symm.trans h2
    · intro h
      exact (LinearPMap.mem_graph_iff _).2 ⟨⟨p.1, trivial⟩, rfl, h⟩
  show IsClosed (J1.graph : Set (L2R × L2R))
  rw [e]
  exact isClosed_eq continuous_fst continuous_snd

theorem J1_int : Intertw S S J1 := ⟨fun _ _ _ => ⟨trivial, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩

theorem J1_ne : ∃ x : J1.domain, J1 x ≠ 0 := by
  obtain ⟨a, -, a0⟩ := D1_ne
  exact ⟨⟨a, trivial⟩, a0⟩

theorem closed_intertwiner_nonempty : hyp% closed_intertwiner :=
  ⟨L2R, L2R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, S, S_irred, J1, J1_closed, J1_int, J1_ne, trivial⟩

theorem closable_intertwiner_nonempty : hyp% closable_intertwiner :=
  ⟨L2R, L2R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, S, S_irred, J1,
    ⟨J1, IsClosed.submodule_topologicalClosure_eq J1_closed⟩, J1_int, J1_ne, trivial⟩

end CFT.PhysInner
