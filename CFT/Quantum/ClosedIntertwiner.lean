/-
  VI.6：既約な表現からの絡作用素は、閉じられる（可閉）だけで有界になり、内積を正の定数倍する。

  J は定義域が T・V で不変で、その上で J T(t) = T′(t) J、J V(u) = V′(u) J をみたす 0 でない線形写像。定義域の稠密性は仮定しない（既約性から出る）。
  J のグラフ Γ ⊂ H × H′ は T ⊕ T′、V ⊕ V′ で不変な閉部分空間なので、Γ の上にも表現がある。射影 π₁ : Γ → H の随伴 π₁* : H → Γ は
  既約な R からの有界な絡作用素だから、`inner_unique` より π₁π₁* = c > 0。よって π₁ は全射で、J = c⁻¹π₂π₁* は H の全体で有界。
  * `closed_intertwiner`：J が閉なら定義域は H の全体で、J は有界、内積は正の定数倍
  * `closable_intertwiner`：J が可閉なら、有界な絡作用素に延び、内積は正の定数倍
  可閉を外すと成り立たない（`NonclosableIntertwiner`）。
-/
import CFT.Quantum.AffineUniqueness
import CFT.Foundations.HypothesisType
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.LinearPMap

open Set Real Filter Topology

namespace CFT.PhysInner

/-! ### 表現の直和と制限 -/

section Sum

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- H ⊕ H′（定義） -/
abbrev W2 (H H' : Type*) : Type _ := WithLp 2 (H × H')

/-- A ⊕ A′（定義） -/
noncomputable def sumL (A : H →L[ℂ] H) (A' : H' →L[ℂ] H') : W2 H H' →L[ℂ] W2 H H' :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H H').symm : (H × H') →L[ℂ] W2 H H').comp
    ((A.prodMap A').comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H' : W2 H H' →L[ℂ] (H × H')))

theorem sumL_fst (A : H →L[ℂ] H) (A' : H' →L[ℂ] H') (x : W2 H H') : (sumL A A' x).fst = A x.fst := rfl
theorem sumL_snd (A : H →L[ℂ] H) (A' : H' →L[ℂ] H') (x : W2 H H') : (sumL A A' x).snd = A' x.snd := rfl

theorem w2_ext {x y : W2 H H'} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y := Prod.ext h k

theorem w2_nsq (x : W2 H H') : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x

theorem w2_inner (x y : W2 H H') : (inner x y : ℂ) = inner x.fst y.fst + inner x.snd y.snd := WithLp.prod_inner_apply x y

/-- 組にする写像の連続性 -/
theorem w2_cont {X : Type*} [TopologicalSpace X] {f : X → W2 H H'} {s : Set X} (h : ContinuousOn (fun x => (f x).fst) s)
    (k : ContinuousOn (fun x => (f x).snd) s) : ContinuousOn f s :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H').symm.continuous.comp_continuousOn (h.prod k)

theorem w2_tendsto {X : Type*} {l : Filter X} {f : X → W2 H H'} (h : Tendsto (fun x => (f x).fst) l (𝓝 0))
    (k : Tendsto (fun x => (f x).snd) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have e := ((WithLp.prodContinuousLinearEquiv 2 ℂ H H').symm.continuous.tendsto (0, 0)).comp (h.prod_mk_nhds k)
  exact e

variable (R : Rep H) (R' : Rep H')

/-- 表現の直和（定義） -/
noncomputable def sumR : Rep (W2 H H') where
  T t := sumL (R.T t) (R'.T t)
  V u := sumL (R.V u) (R'.V u)
  T_zero := ContinuousLinearMap.ext fun x => w2_ext (by rw [sumL_fst, R.T_zero]; rfl) (by rw [sumL_snd, R'.T_zero]; rfl)
  T_add s t hs ht := ContinuousLinearMap.ext fun x => w2_ext (by rw [sumL_fst, R.T_add s t hs ht]; rfl) (by rw [sumL_snd, R'.T_add s t hs ht]; rfl)
  T_symm t ht x y := by
    rw [w2_inner, w2_inner, sumL_fst, sumL_snd, sumL_fst, sumL_snd, R.T_symm t ht, R'.T_symm t ht]
  T_le t ht x := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [w2_nsq, w2_nsq, sumL_fst, sumL_snd]
    exact add_le_add (pow_le_pow_left (norm_nonneg _) (R.T_le t ht _) 2) (pow_le_pow_left (norm_nonneg _) (R'.T_le t ht _) 2)
  T_cont x := w2_cont (R.T_cont x.fst) (R'.T_cont x.snd)
  T_lim x := w2_tendsto (R.T_lim x.fst) (R'.T_lim x.snd)
  V_zero := ContinuousLinearMap.ext fun x => w2_ext (by rw [sumL_fst, R.V_zero]; rfl) (by rw [sumL_snd, R'.V_zero]; rfl)
  V_add u v := ContinuousLinearMap.ext fun x => w2_ext (by rw [sumL_fst, R.V_add]; rfl) (by rw [sumL_snd, R'.V_add]; rfl)
  V_norm u x := by
    have e : ‖sumL (R.V u) (R'.V u) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [w2_nsq, w2_nsq, sumL_fst, sumL_snd, R.V_norm, R'.V_norm]
    have f := congrArg Real.sqrt e
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at f
  V_cont x := continuous_iff_continuousOn_univ.2 (w2_cont (R.V_cont x.fst).continuousOn (R'.V_cont x.snd).continuousOn)
  comm u t ht := ContinuousLinearMap.ext fun x => w2_ext
    (congrArg (fun A : H →L[ℂ] H => A x.fst) (R.comm u t ht)) (congrArg (fun A : H' →L[ℂ] H' => A x.snd) (R'.comm u t ht))

variable (K : Submodule ℂ H) (hT : ∀ t, 0 ≤ t → ∀ x ∈ K, R.T t x ∈ K) (hV : ∀ u, ∀ x ∈ K, R.V u x ∈ K)

/-- 不変な部分空間への制限（定義）。t < 0 では |t| を使う（要請に現れるのは t ≥ 0 だけ） -/
noncomputable def restR : Rep K where
  T t := ((R.T |t|).comp K.subtypeL).codRestrict K fun x => hT _ (abs_nonneg t) x x.2
  V u := ((R.V u).comp K.subtypeL).codRestrict K fun x => hV u x x.2
  T_zero := ContinuousLinearMap.ext fun x => Subtype.ext (by
    show R.T |0| x = x
    rw [abs_zero, R.T_zero]
    rfl)
  T_add s t hs ht := ContinuousLinearMap.ext fun x => Subtype.ext (by
    show R.T |s + t| x = R.T |s| (R.T |t| x)
    rw [abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (add_nonneg hs ht), R.T_add s t hs ht]
    rfl)
  T_symm t _ x y := R.T_symm _ (abs_nonneg t) x y
  T_le t _ x := R.T_le _ (abs_nonneg t) x
  T_cont x := by
    refine ContinuousOn.subtype_mk (f := fun t => R.T |t| x) ?_ _
    exact (R.T_cont x).comp continuous_abs.continuousOn fun t _ => abs_nonneg t
  T_lim x := by
    refine tendsto_subtype_rng.2 ?_
    exact (R.T_lim x).comp tendsto_abs_atTop_atTop
  V_zero := ContinuousLinearMap.ext fun x => Subtype.ext (by
    show R.V 0 x = x
    rw [R.V_zero]
    rfl)
  V_add u v := ContinuousLinearMap.ext fun x => Subtype.ext (congrArg (fun A : H →L[ℂ] H => A x) (R.V_add u v))
  V_norm u x := R.V_norm u x
  V_cont x := Continuous.subtype_mk (R.V_cont x) _
  comm u t ht := ContinuousLinearMap.ext fun x => Subtype.ext (by
    show R.V u (R.T |t| x) = R.T |rexp u * t| (R.V u x)
    rw [abs_of_nonneg ht, abs_of_nonneg (mul_nonneg (Real.exp_pos u).le ht)]
    exact congrArg (fun A : H →L[ℂ] H => A x) (R.comm u t ht))

theorem restR_T {t : ℝ} (ht : 0 ≤ t) (x : K) : (((restR R K hT hV).T t x : K) : H) = R.T t x := by
  show R.T |t| x = _
  rw [abs_of_nonneg ht]
theorem restR_V (u : ℝ) (x : K) : (((restR R K hT hV).V u x : K) : H) = R.V u x := rfl

end Sum

/-! ### 閉じた絡作用素 -/

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {R : Rep H} {R' : Rep H'}

/-- J が定義域の上で T・V と交換すること（定義） -/
structure Intertw (R : Rep H) (R' : Rep H') (J : H →ₗ.[ℂ] H') : Prop where
  T : ∀ t, 0 ≤ t → ∀ x : J.domain, ∃ m : R.T t x ∈ J.domain, J ⟨R.T t x, m⟩ = R'.T t (J x)
  V : ∀ u, ∀ x : J.domain, ∃ m : R.V u x ∈ J.domain, J ⟨R.V u x, m⟩ = R'.V u (J x)

/-- 補題（重）：グラフで書いた形。T ⊕ T′、V ⊕ V′ で不変な閉部分空間 G が、H の側に 0 でない元をもつなら、
    有界な A : H → H′ で (x, Ax) ∈ G が全部の x で成り立つものがあり、A は絡作用素 -/
theorem graph_section (ir : Irred R) {G : Submodule ℂ (W2 H H')} (hc : IsClosed (G : Set (W2 H H'))) (g0 : ∃ w ∈ G, w.fst ≠ 0)
    (gT : ∀ t, 0 ≤ t → ∀ w ∈ G, (sumR R R').T t w ∈ G) (gV : ∀ u, ∀ w ∈ G, (sumR R R').V u w ∈ G) :
    ∃ A : H →L[ℂ] H', (∀ x, ∃ w ∈ G, w.fst = x ∧ w.snd = A x) ∧ (∀ t, 0 ≤ t → ∀ x, A (R.T t x) = R'.T t (A x)) ∧
      ∀ u x, A (R.V u x) = R'.V u (A x) := by
  haveI : CompleteSpace G := hc.completeSpace_coe
  let RG := restR (sumR R R') G gT gV
  let e : W2 H H' →L[ℂ] (H × H') := (WithLp.prodContinuousLinearEquiv 2 ℂ H H' : W2 H H' →L[ℂ] (H × H'))
  let p1 : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H').comp (e.comp G.subtypeL)
  let p2 : G →L[ℂ] H' := (ContinuousLinearMap.snd ℂ H H').comp (e.comp G.subtypeL)
  have e1 : ∀ w : G, p1 w = (w : W2 H H').fst := fun _ => rfl
  have e2 : ∀ w : G, p2 w = (w : W2 H H').snd := fun _ => rfl
  let A : H →L[ℂ] G := ContinuousLinearMap.adjoint p1
  have ad : ∀ (x : H) (w : G), (inner (A x) w : ℂ) = inner x (p1 w) := fun x w => ContinuousLinearMap.adjoint_inner_left p1 w x
  have AT : ∀ t, 0 ≤ t → ∀ x, A (R.T t x) = RG.T t (A x) := fun t ht x => by
    refine ext_inner_right ℂ fun w => ?_
    have k : p1 (RG.T t w) = R.T t (p1 w) := by
      rw [e1, restR_T _ _ _ _ ht]
      rfl
    rw [ad, R.T_symm t ht, RG.T_symm t ht, ad, k]
  have AV : ∀ u x, A (R.V u x) = RG.V u (A x) := fun u x => by
    refine ext_inner_right ℂ fun w => ?_
    have k : p1 (RG.V (-u) w) = R.V (-u) (p1 w) := rfl
    rw [ad, V_adj R, V_adj RG, ad, k]
  have A0 : A ≠ 0 := fun h => by
    obtain ⟨w, hw, w0⟩ := g0
    refine w0 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
    have k := ad w.fst ⟨w, hw⟩
    rw [h, ContinuousLinearMap.zero_apply, inner_zero_left] at k
    exact k.symm
  obtain ⟨c, c0, hcA⟩ := inner_unique ir A0 AT AV
  have cc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
  have pA : ∀ x, p1 (A x) = (c : ℂ) • x := fun x => by
    refine ext_inner_left ℂ fun y => ?_
    rw [← ad, hcA, inner_smul_right]
  have k2 : ∀ t, 0 ≤ t → ∀ w : G, p2 (RG.T t w) = R'.T t (p2 w) := fun t ht w => by
    rw [e2, restR_T _ _ _ _ ht]
    rfl
  refine ⟨(c : ℂ)⁻¹ • p2.comp A, fun x => ⟨((c : ℂ)⁻¹ • A x : G), ((c : ℂ)⁻¹ • A x : G).2, ?_, ?_⟩, fun t ht x => ?_, fun u x => ?_⟩
  · rw [← e1, ContinuousLinearMap.map_smul, pA, smul_smul, inv_mul_cancel₀ cc, one_smul]
  · rw [← e2, ContinuousLinearMap.map_smul]
    rfl
  · show (c : ℂ)⁻¹ • p2 (A (R.T t x)) = R'.T t ((c : ℂ)⁻¹ • p2 (A x))
    rw [AT t ht, k2 t ht, ContinuousLinearMap.map_smul]
  · show (c : ℂ)⁻¹ • p2 (A (R.V u x)) = R'.V u ((c : ℂ)⁻¹ • p2 (A x))
    rw [AV, ContinuousLinearMap.map_smul]
    rfl

/-- 補題（中）：可閉な J について -/
theorem closable_core (ir : Irred R) {J J' : H →ₗ.[ℂ] H'} (hJ : J.graph.topologicalClosure = J'.graph) (h : Intertw R R' J)
    (j0 : ∃ x : J.domain, J x ≠ 0) :
    ∃ A : H →L[ℂ] H', A ≠ 0 ∧ J'.domain = ⊤ ∧ (∀ x : J'.domain, J' x = A x) ∧ (∀ x : J.domain, J x = A x) ∧
      (∀ t, 0 ≤ t → ∀ x, A (R.T t x) = R'.T t (A x)) ∧ ∀ u x, A (R.V u x) = R'.V u (A x) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H'
  let G : Submodule ℂ (W2 H H') := J'.graph.comap (e : W2 H H' →ₗ[ℂ] (H × H'))
  have hcl : IsClosed (J'.graph : Set (H × H')) := by
    rw [← hJ]
    exact J.graph.isClosed_topologicalClosure
  have hc : IsClosed (G : Set (W2 H H')) := hcl.preimage e.continuous
  have inv : ∀ (B : H →L[ℂ] H) (B' : H' →L[ℂ] H'), (∀ x : J.domain, ∃ m : B x ∈ J.domain, J ⟨B x, m⟩ = B' (J x)) →
      ∀ w ∈ G, sumL B B' w ∈ G := fun B B' hB w hw => by
    have hw' : e w ∈ J.graph.topologicalClosure := by
      rw [hJ]
      exact hw
    have m : MapsTo (B.prodMap B') (J.graph : Set (H × H')) (J.graph : Set (H × H')) := fun p hp => by
      obtain ⟨x, x1, x2⟩ := LinearPMap.mem_graph_iff.1 hp
      obtain ⟨m, hm⟩ := hB x
      refine LinearPMap.mem_graph_iff.2 ⟨⟨B x, m⟩, ?_, ?_⟩
      · show B x = B p.1
        rw [x1]
      · show J ⟨B x, m⟩ = B' p.2
        rw [hm, x2]
    have q : (B.prodMap B') (e w) ∈ J.graph.topologicalClosure := m.closure (B.prodMap B').continuous hw'
    rw [hJ] at q
    exact q
  have le : J.graph ≤ J'.graph := by
    rw [← hJ]
    exact J.graph.le_topologicalClosure
  have fx : ∀ (w : W2 H H'), w ∈ G → ∃ x : J'.domain, (x : H) = w.fst ∧ J' x = w.snd := fun w hw => LinearPMap.mem_graph_iff.1 hw
  have g0 : ∃ w ∈ G, w.fst ≠ 0 := by
    obtain ⟨x, hx⟩ := j0
    refine ⟨e.symm ((x : H), J x), le (J.mem_graph x), fun h0 => hx ?_⟩
    have x0 : x = 0 := Subtype.ext h0
    rw [x0, LinearPMap.map_zero]
  obtain ⟨A, a1, a2, a3⟩ := graph_section (R := R) (R' := R') ir hc g0 (fun t ht w hw => inv _ _ (h.T t ht) w hw) fun u w hw => inv _ _ (h.V u) w hw
  have val : ∀ x : J'.domain, J' x = A x := fun x => by
    obtain ⟨w, hw, w1, w2⟩ := a1 x
    obtain ⟨y, y1, y2⟩ := fx w hw
    have xy : y = x := Subtype.ext (y1.trans w1)
    rw [← w2, ← y2, xy]
  have val' : ∀ x : J.domain, J x = A x := fun x => by
    obtain ⟨y, y1, y2⟩ := LinearPMap.mem_graph_iff.1 (le (J.mem_graph x))
    have y1' : (y : H) = x := y1
    have y2' : J' y = J x := y2
    rw [← y2', val, y1']
  refine ⟨A, fun A0 => ?_, ?_, val, val', a2, a3⟩
  · obtain ⟨x, hx⟩ := j0
    refine hx ?_
    rw [val', A0]
    rfl
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨w, hw, w1, -⟩ := a1 x
    obtain ⟨y, y1, -⟩ := fx w hw
    rw [← w1, ← y1]
    exact y.2

/-- 定理（重・主）：可閉な絡作用素は有界な絡作用素に延び、内積を正の定数倍する -/
theorem closable_intertwiner (ir : Irred R) {J : H →ₗ.[ℂ] H'} (hJ : J.IsClosable) (h : Intertw R R' J) (j0 : ∃ x : J.domain, J x ≠ 0) :
    (∃ A : H →L[ℂ] H', (∀ x : J.domain, J x = A x) ∧ (∀ t, 0 ≤ t → ∀ x, A (R.T t x) = R'.T t (A x)) ∧ ∀ u x, A (R.V u x) = R'.V u (A x)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x y : J.domain, (inner (J x) (J y) : ℂ) = c * inner (x : H) (y : H) := by
  obtain ⟨J', hJ'⟩ := hJ
  obtain ⟨A, A0, -, -, a1, a2, a3⟩ := closable_core ir hJ' h j0
  obtain ⟨c, c0, hc⟩ := inner_unique ir A0 a2 a3
  exact ⟨⟨A, a1, a2, a3⟩, c, c0, fun x y => by rw [a1, a1, hc]⟩

/-- 定理（重・主）：閉な絡作用素は、定義域が H の全体で有界 -/
theorem closed_intertwiner (ir : Irred R) {J : H →ₗ.[ℂ] H'} (hJ : J.IsClosed) (h : Intertw R R' J) (j0 : ∃ x : J.domain, J x ≠ 0) :
    J.domain = ⊤ ∧ (∃ A : H →L[ℂ] H', ∀ x : J.domain, J x = A x) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x y : J.domain, (inner (J x) (J y) : ℂ) = c * inner (x : H) (y : H) := by
  have e : J.graph.topologicalClosure = J.graph := IsClosed.submodule_topologicalClosure_eq hJ
  obtain ⟨A, -, d, a1, -, -, -⟩ := closable_core ir e h j0
  exact ⟨d, ⟨A, a1⟩, (closable_intertwiner ir ⟨J, e⟩ h j0).2⟩

end CFT.PhysInner
