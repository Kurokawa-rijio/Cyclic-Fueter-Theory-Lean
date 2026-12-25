/-
  VI.6 の段 5：同じ行列要素をもつ巡回ベクトルがあれば、表現はユニタリ同値。

  * `gram_equiv`：内積の値がすべて等しい二つの族があり、どちらも張る部分空間が稠密なら、族を対応させるユニタリがある。
  * `vacuum`：P ≠ 0 なら、単位ベクトル z で ⟨z, V(b)T(s)z⟩ = c(b, s)/c(0, 0) となるものがある。c(0, 0) = log(9/8)。値は表現によらない。
  * `irred_cyclic`：既約 (P3) なら、0 でないベクトルの軌道の張る部分空間は稠密。
  * `equiv_of_vacuum`：そのような z をもつ二つの表現は、軌道が稠密ならユニタリ同値。
-/
import CFT.Quantum.AffineNonvanishing
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-! ### 族の対応からユニタリへ -/

section Gram

variable {ι H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

theorem gram_norm {v : ι → H} {v' : ι → H'} (g : ∀ i j, (inner (v i) (v j) : ℂ) = inner (v' i) (v' j)) (a : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ v a‖ = ‖Finsupp.linearCombination ℂ v' a‖ := by
  have e : (inner (Finsupp.linearCombination ℂ v a) (Finsupp.linearCombination ℂ v a) : ℂ)
      = inner (Finsupp.linearCombination ℂ v' a) (Finsupp.linearCombination ℂ v' a) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, g]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖Finsupp.linearCombination ℂ v a‖ ^ 2 = ‖Finsupp.linearCombination ℂ v' a‖ ^ 2 := by exact_mod_cast e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e'

/-- 片側：稠密な族から等長写像 -/
theorem gram_isometry [CompleteSpace H'] {v : ι → H} {v' : ι → H'} (g : ∀ i j, (inner (v i) (v j) : ℂ) = inner (v' i) (v' j))
    (d : Dense (Submodule.span ℂ (range v) : Set H)) : ∃ U : H →L[ℂ] H', (∀ x, ‖U x‖ = ‖x‖) ∧ ∀ i, U (v i) = v' i := by
  set L := Finsupp.linearCombination ℂ v
  set L' := Finsupp.linearCombination ℂ v'
  have well : ∀ a b, L a = L b → L' a = L' b := fun a b h => by
    have n := gram_norm g (a - b)
    rw [map_sub, map_sub] at n
    have : L a - L b = 0 := sub_eq_zero.mpr h
    have n' : ‖L a - L b‖ = ‖L' a - L' b‖ := n
    rw [this, norm_zero] at n'
    exact sub_eq_zero.mp (norm_eq_zero.mp n'.symm)
  set S : Submodule ℂ H := LinearMap.range L
  have ch : ∀ x : S, ∃ a, L a = x := fun x => x.2
  choose c hc using ch
  let f : S →ₗ[ℂ] H' :=
    { toFun := fun x => L' (c x)
      map_add' := fun x y => by
        rw [← map_add]
        refine well _ _ ?_
        rw [map_add, hc, hc, hc]
        rfl
      map_smul' := fun r x => by
        show L' (c (r • x)) = r • L' (c x)
        rw [← LinearMap.map_smul]
        refine well _ _ ?_
        rw [LinearMap.map_smul, hc, hc]
        rfl }
  have fn : ∀ x : S, ‖f x‖ = ‖x‖ := fun x => by
    show ‖L' (c x)‖ = ‖(x : H)‖
    rw [← hc x]
    exact (gram_norm g (c x)).symm
  let F : S →L[ℂ] H' := f.mkContinuous 1 fun x => by rw [fn, one_mul]
  have Sd : DenseRange S.subtypeL := by
    have r : range S.subtypeL = (Submodule.span ℂ (range v) : Set H) := by
      rw [← Finsupp.range_linearCombination]
      exact Subtype.range_coe
    show Dense (range S.subtypeL)
    rw [r]
    exact d
  have ui : IsUniformInducing S.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
  set U := F.extend S.subtypeL Sd ui
  have Ue : ∀ x : S, U (x : H) = f x := fun x => F.extend_eq S.subtypeL Sd ui x
  refine ⟨U, fun x => ?_, fun i => ?_⟩
  · have cl : IsClosed {x : H | ‖U x‖ = ‖x‖} := isClosed_eq U.continuous.norm continuous_norm
    exact Sd.induction_on (p := fun x => ‖U x‖ = ‖x‖) x cl fun y => by
      show ‖U (y : H)‖ = ‖(y : H)‖
      rw [Ue, fn]
      rfl
  · have m : v i ∈ S := ⟨Finsupp.single i 1, by
      show Finsupp.linearCombination ℂ v (Finsupp.single i 1) = v i
      rw [Finsupp.linearCombination_single, one_smul]⟩
    have a := Ue ⟨v i, m⟩
    rw [show U (v i) = f ⟨v i, m⟩ from a]
    show L' (c ⟨v i, m⟩) = v' i
    have b : L' (Finsupp.single i 1) = v' i := by
      show Finsupp.linearCombination ℂ v' (Finsupp.single i 1) = v' i
      rw [Finsupp.linearCombination_single, one_smul]
    rw [← b]
    refine well _ _ ?_
    rw [hc]
    show v i = Finsupp.linearCombination ℂ v (Finsupp.single i 1)
    rw [Finsupp.linearCombination_single, one_smul]

theorem dense_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {v : ι → E}
    (d : Dense (Submodule.span ℂ (range v) : Set E)) {A C : E →L[ℂ] F} (h : ∀ i, A (v i) = C (v i)) : A = C := by
  have s : ∀ x ∈ Submodule.span ℂ (range v), A x = C x := fun x hx =>
    (LinearMap.eqOn_span (f := (A : E →ₗ[ℂ] F)) (g := (C : E →ₗ[ℂ] F)) (by rintro _ ⟨i, rfl⟩; exact h i)) hx
  exact ContinuousLinearMap.ext fun x => congrFun (Continuous.ext_on d A.continuous C.continuous s) x

/-- 種類：定理。内積の値がすべて等しく、張る部分空間が稠密な二つの族は、ユニタリで対応する -/
theorem gram_equiv [CompleteSpace H] [CompleteSpace H'] {v : ι → H} {v' : ι → H'}
    (g : ∀ i j, (inner (v i) (v j) : ℂ) = inner (v' i) (v' j))
    (d : Dense (Submodule.span ℂ (range v) : Set H)) (d' : Dense (Submodule.span ℂ (range v') : Set H')) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ i, U (v i) = v' i := by
  obtain ⟨U, un, uv⟩ := gram_isometry g d
  obtain ⟨W, -, wv⟩ := gram_isometry (fun i j => (g i j).symm) d'
  have wu : W.comp U = ContinuousLinearMap.id ℂ H := dense_eq d fun i => by
    show W (U (v i)) = v i
    rw [uv, wv]
  have uw : U.comp W = ContinuousLinearMap.id ℂ H' := dense_eq d' fun i => by
    show U (W (v' i)) = v' i
    rw [wv, uv]
  let e : H ≃ₗ[ℂ] H' := LinearEquiv.ofLinear (U : H →ₗ[ℂ] H') (W : H' →ₗ[ℂ] H)
    (LinearMap.ext fun x => congrArg (fun A : H' →L[ℂ] H' => A x) uw)
    (LinearMap.ext fun x => congrArg (fun A : H →L[ℂ] H => A x) wu)
  exact ⟨⟨e, un⟩, uv⟩

end Gram

/-! ### 真空ベクトル -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

theorem cf_zero : cf 0 0 = Real.log (9 / 8) := by
  unfold cf p1 p2 p3 p4
  rw [neg_zero, Real.exp_zero, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem cf_zero_pos : 0 < cf 0 0 := by
  rw [cf_zero]
  exact Real.log_pos (by norm_num)

/-- 種類：定理。P ≠ 0 なら、行列要素が表現によらない単位ベクトルがある -/
theorem vacuum [CompleteSpace H] (h : P R ≠ 0) :
    ∃ z : H, ‖z‖ = 1 ∧ ∀ b s, 0 ≤ s → (inner z (R.V b (R.T s z)) : ℂ) = cf b s / cf 0 0 := by
  obtain ⟨y, hy⟩ : ∃ y, P R y ≠ 0 := by
    by_contra k
    push_neg at k
    exact h (ContinuousLinearMap.ext k)
  set w := P R y
  have c0 : ((cf 0 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cf_zero_pos.ne'
  have Pw : P R w = (cf 0 0 : ℂ) • w := by
    have a := reproducing R 0 le_rfl y
    rw [R.V_zero, R.T_zero] at a
    exact a
  have m : ∀ b s, 0 ≤ s → (inner w (R.V b (R.T s w)) : ℂ) = cf b s / cf 0 0 * inner w w := fun b s hs => by
    have a : (inner (P R w) (R.V b (R.T s w)) : ℂ) = inner w (P R (R.V b (R.T s w))) := P_symm R _ _
    rw [reproducing R b hs y, Pw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at a
    rw [div_mul_eq_mul_div, eq_div_iff c0, mul_comm]
    exact a
  have n0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, fun b s hs => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  · rw [_root_.map_smul, _root_.map_smul, inner_smul_left, inner_smul_right, m b s hs, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    have q : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n0
    push_cast
    show (‖w‖ : ℂ)⁻¹ * ((‖w‖ : ℂ)⁻¹ * ((cf b s : ℂ) / (cf 0 0 : ℂ) * (‖w‖ : ℂ) ^ 2)) = _
    field_simp
    ring

/-! ### 軌道 -/

/-- 軌道 V(b)T(s)z、s ≥ 0（定義） -/
noncomputable def orb (z : H) (i : ℝ × {s : ℝ // 0 ≤ s}) : H := R.V i.1 (R.T i.2 z)

theorem T_V (u : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : H) : R.T t (R.V u x) = R.V u (R.T (rexp (-u) * t) x) := by
  rw [V_T R u (mul_nonneg (Real.exp_pos _).le ht), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- 軌道の内積は、z の行列要素だけで決まる -/
theorem orb_gram [CompleteSpace H] (z : H) (i j : ℝ × {s : ℝ // 0 ≤ s}) : (inner (orb R z i) (orb R z j) : ℂ)
    = inner z (R.V (j.1 - i.1) (R.T (rexp (-(j.1 - i.1)) * i.2 + j.2) z)) := by
  have p := mul_nonneg (Real.exp_pos (-(j.1 - i.1))).le i.2.2
  unfold orb
  rw [V_adj, V_mul_apply, R.T_symm _ i.2.2, T_V R _ i.2.2, neg_add_eq_sub, T_mul_apply R p j.2.2]

/-- 要請 (P3)（定義）：T と V で不変な閉部分空間は 0 と全体だけ -/
def Irred : Prop := ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ t, 0 ≤ t → ∀ x ∈ K, R.T t x ∈ K) → (∀ u, ∀ x ∈ K, R.V u x ∈ K) →
  K = ⊥ ∨ K = ⊤

theorem orb_V (z : H) (u : ℝ) (i : ℝ × {s : ℝ // 0 ≤ s}) : R.V u (orb R z i) = orb R z (u + i.1, i.2) := V_mul_apply R _ _ _

theorem orb_T (z : H) {t : ℝ} (ht : 0 ≤ t) (i : ℝ × {s : ℝ // 0 ≤ s}) : R.T t (orb R z i)
    = orb R z (i.1, ⟨rexp (-i.1) * t + i.2, add_nonneg (mul_nonneg (Real.exp_pos _).le ht) i.2.2⟩) := by
  unfold orb
  rw [T_V R _ ht, T_mul_apply R (mul_nonneg (Real.exp_pos _).le ht) i.2.2]

theorem span_inv {v : ℝ × {s : ℝ // 0 ≤ s} → H} {A : H →L[ℂ] H} (h : ∀ i, ∃ j, A (v i) = v j) :
    ∀ x ∈ (Submodule.span ℂ (range v)).topologicalClosure, A x ∈ (Submodule.span ℂ (range v)).topologicalClosure := fun x hx => by
  have a : MapsTo A (Submodule.span ℂ (range v) : Set H) (Submodule.span ℂ (range v) : Set H) := fun y hy => by
    refine Submodule.span_induction (p := fun y _ => A y ∈ Submodule.span ℂ (range v)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, e⟩ := h i
      rw [e]
      exact Submodule.subset_span ⟨j, rfl⟩
    · show A 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro p q _ _ hp hq
      show A (p + q) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hp hq
    · intro c p _ hp
      show A (c • p) ∈ _
      rw [_root_.map_smul]
      exact Submodule.smul_mem _ c hp
  exact a.closure A.continuous hx

/-- 種類：定理。既約なら 0 でないベクトルの軌道の張る部分空間は稠密 -/
theorem irred_cyclic (ir : Irred R) {z : H} (hz : z ≠ 0) : Dense (Submodule.span ℂ (range (orb R z)) : Set H) := by
  set K := (Submodule.span ℂ (range (orb R z))).topologicalClosure
  have k := ir K (Submodule.isClosed_topologicalClosure _) (fun t ht => span_inv fun i => ⟨_, orb_T R z ht i⟩)
    fun u => span_inv fun i => ⟨_, orb_V R z u i⟩
  have zK : z ∈ K := by
    have m : orb R z (0, ⟨0, le_rfl⟩) ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
    have e : orb R z (0, ⟨0, le_rfl⟩) = z := by
      show R.V 0 (R.T 0 z) = z
      rw [R.V_zero, R.T_zero]
      rfl
    rwa [e] at m
  have top : K = ⊤ := k.resolve_left fun b => by
    rw [b] at zK
    exact hz ((Submodule.mem_bot ℂ).mp zK)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr top

/-! ### 同値 -/

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- ユニタリ同値（定義） -/
def Equivalent (R : Rep H) (R' : Rep H') : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] H', (∀ t, 0 ≤ t → ∀ x, U (R.T t x) = R'.T t (U x)) ∧ ∀ u x, U (R.V u x) = R'.V u (U x)

/-- 種類：定理。行列要素が等しい巡回ベクトルをもつ二つの表現はユニタリ同値 -/
theorem equiv_of_vacuum [CompleteSpace H] [CompleteSpace H'] {R : Rep H} {R' : Rep H'} {z : H} {z' : H'}
    (m : ∀ b s, 0 ≤ s → (inner z (R.V b (R.T s z)) : ℂ) = inner z' (R'.V b (R'.T s z')))
    (d : Dense (Submodule.span ℂ (range (orb R z)) : Set H)) (d' : Dense (Submodule.span ℂ (range (orb R' z')) : Set H')) :
    Equivalent R R' := by
  obtain ⟨U, hU⟩ := gram_equiv (v := orb R z) (v' := orb R' z') (fun i j => by
    rw [orb_gram, orb_gram]
    exact m _ _ (add_nonneg (mul_nonneg (Real.exp_pos _).le i.2.2) j.2.2)) d d'
  set W : H →L[ℂ] H' := (U.toContinuousLinearEquiv : H →L[ℂ] H')
  have Wv : ∀ i, W (orb R z i) = orb R' z' i := hU
  refine ⟨U, fun t ht x => ?_, fun u x => ?_⟩
  · have e : W.comp (R.T t) = (R'.T t).comp W := dense_eq d fun i => by
      show W (R.T t (orb R z i)) = R'.T t (W (orb R z i))
      rw [orb_T R z ht, Wv, Wv, orb_T R' z' ht]
    exact congrArg (fun A : H →L[ℂ] H' => A x) e
  · have e : W.comp (R.V u) = (R'.V u).comp W := dense_eq d fun i => by
      show W (R.V u (orb R z i)) = R'.V u (W (orb R z i))
      rw [orb_V, Wv, Wv, orb_V]
    exact congrArg (fun A : H →L[ℂ] H' => A x) e

end CFT.PhysInner
