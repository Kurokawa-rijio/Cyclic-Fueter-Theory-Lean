/-
  VI.6 の段 6c：表現と内積の一意性。

  * `classification`：(P1)(P2)(P3) をみたす 0 でない表現は、どれも標準の表現 S とユニタリ同値。外部の分類定理は使わない。
  * `inner_unique`：既約な表現から別の表現への 0 でない有界な絡作用素 J は、内積を正の定数倍するだけ。
    同じ観測量の表現を与え、有界に移り合う二つの内積は、正の定数倍を除いて一致する。「有界」は「可閉」に弱められる（`ClosedIntertwiner`）。
-/
import CFT.Quantum.AffineStandardIrreducible

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

section Equiv

variable {H H' H'' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] {R : Rep H} {R' : Rep H'} {R'' : Rep H''}

theorem Equivalent.symm (h : Equivalent R R') : Equivalent R' R := by
  obtain ⟨U, a, b⟩ := h
  refine ⟨U.symm, fun t ht x => ?_, fun u x => ?_⟩
  · refine U.injective ?_
    rw [a t ht, U.apply_symm_apply, U.apply_symm_apply]
  · refine U.injective ?_
    rw [b, U.apply_symm_apply, U.apply_symm_apply]

theorem Equivalent.trans (h : Equivalent R R') (k : Equivalent R' R'') : Equivalent R R'' := by
  obtain ⟨U, a, b⟩ := h
  obtain ⟨W, c, d⟩ := k
  refine ⟨U.trans W, fun t ht x => ?_, fun u x => ?_⟩
  · show W (U (R.T t x)) = R''.T t (W (U x))
    rw [a t ht, c t ht]
  · show W (U (R.V u x)) = R''.V u (W (U x))
    rw [b, d]

theorem twist_V (μ u : ℝ) (x : H) : (twist R μ).V u x = ph μ u • R.V u x := rfl

theorem Equivalent.twist (h : Equivalent R R') (μ : ℝ) : Equivalent (twist R μ) (twist R' μ) := by
  obtain ⟨U, a, b⟩ := h
  refine ⟨U, a, fun u x => ?_⟩
  rw [twist_V, twist_V, LinearIsometryEquiv.map_smul, b]

theorem twist_twist (R : Rep H) (μ : ℝ) : Equivalent (CFT.PhysInner.twist (CFT.PhysInner.twist R μ) (-μ)) R :=
  ⟨LinearIsometryEquiv.refl ℂ H, fun _ _ _ => rfl, fun u x => by
    show ph (-μ) u • ph μ u • R.V u x = R.V u x
    rw [smul_smul, ph_neg_mul, one_smul]⟩

theorem irred_twist (ir : Irred R) (μ : ℝ) : Irred (CFT.PhysInner.twist R μ) := fun K hc hT hV =>
  ir K hc hT fun u x hx => by
    have m := K.smul_mem (ph (-μ) u) (hV u x hx)
    rw [twist_V, smul_smul, ph_neg_mul, one_smul] at m
    exact m

theorem equiv_up_to_phase [CompleteSpace H] [CompleteSpace H'] [Nontrivial H] [Nontrivial H'] (ir : Irred R) (ir' : Irred R') :
    ∃ μ ν, Equivalent (CFT.PhysInner.twist R μ) (CFT.PhysInner.twist R' ν) := by
  obtain ⟨μ, hμ⟩ := exists_P_ne_zero R
  obtain ⟨ν, hν⟩ := exists_P_ne_zero R'
  obtain ⟨z, z1, hz⟩ := vacuum _ hμ
  obtain ⟨w, w1, hw⟩ := vacuum _ hν
  have z0 : z ≠ 0 := fun h => by
    rw [h, norm_zero] at z1
    exact zero_ne_one z1
  have w0 : w ≠ 0 := fun h => by
    rw [h, norm_zero] at w1
    exact zero_ne_one w1
  exact ⟨μ, ν, equiv_of_vacuum (fun b s hs => by rw [hz b s hs, hw b s hs]) (irred_cyclic _ (irred_twist ir μ) z0)
    (irred_cyclic _ (irred_twist ir' ν) w0)⟩

end Equiv

instance : Nontrivial L2R := by
  refine ⟨⟨indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ), 0, fun h => ?_⟩⟩
  have n := congrArg norm h
  rw [norm_indicatorConstLp two_ne_zero ENNReal.two_ne_top, norm_zero] at n
  simp at n

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {R : Rep H} {R' : Rep H'}

/-- 種類：定理（重）。(P1)(P2)(P3) をみたす 0 でない表現は、標準の表現とユニタリ同値 -/
theorem classification [Nontrivial H] (ir : Irred R) : Equivalent R S := by
  obtain ⟨μ, ν, h⟩ := equiv_up_to_phase ir S_irred
  exact ((twist_twist R μ).symm.trans ((h.trans (twist_equiv ν)).twist (-μ))).trans (twist_equiv (-μ))

/-! ### 内積の一意性 -/

/-- P の固有ベクトルの行列要素 -/
theorem eig {w : H} (h : P R w = (cf 0 0 : ℂ) • w) {b s : ℝ} (hs : 0 ≤ s) :
    (inner w (R.V b (R.T s w)) : ℂ) = cf b s / cf 0 0 * inner w w := by
  have c0 : ((cf 0 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cf_zero_pos.ne'
  have r := congrArg (fun q => (inner w q : ℂ)) (reproducing R b hs w)
  simp only [h] at r
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, inner_smul_right, inner_smul_right,
    inner_smul_right, ← P_symm, h, inner_smul_left, Complex.conj_ofReal] at r
  field_simp
  have r' := mul_left_cancel₀ c0 (r.trans (by ring : _ = (cf 0 0 : ℂ) * ((cf b s : ℂ) * inner w w)))
  linear_combination r'

/-- 絡作用素は P を P に移す -/
theorem J_P {J : H →L[ℂ] H'} (jT : ∀ t, 0 ≤ t → ∀ x, J (R.T t x) = R'.T t (J x)) (jV : ∀ u x, J (R.V u x) = R'.V u (J x)) (x : H) :
    J (P R x) = P R' (J x) := by
  have jB : ∀ x, J (B R 1 x) = B R' 1 (J x) := fun x => by
    show J (R.T 1 x - R.T (2 * 1) x) = R'.T 1 (J x) - R'.T (2 * 1) (J x)
    rw [map_sub, jT 1 zero_le_one, jT (2 * 1) (by norm_num)]
  rw [P_apply, P_apply, ← ContinuousLinearMap.integral_comp_comm J (P_int R x)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show J (B R 1 (R.V u (B R 1 x))) = B R' 1 (R'.V u (B R' 1 (J x)))
  rw [jB, jV, jB]

/-- 種類：定理（重）。既約な表現からの 0 でない有界な絡作用素は、内積を正の定数倍する -/
theorem inner_unique (ir : Irred R) {J : H →L[ℂ] H'} (j0 : J ≠ 0) (jT : ∀ t, 0 ≤ t → ∀ x, J (R.T t x) = R'.T t (J x))
    (jV : ∀ u x, J (R.V u x) = R'.V u (J x)) : ∃ c : ℝ, 0 < c ∧ ∀ x y, (inner (J x) (J y) : ℂ) = c * inner x y := by
  obtain ⟨x0, hx0⟩ : ∃ x, J x ≠ 0 := by
    by_contra k
    push_neg at k
    exact j0 (ContinuousLinearMap.ext k)
  haveI : Nontrivial H := ⟨⟨x0, 0, fun h => hx0 (by rw [h, map_zero])⟩⟩
  obtain ⟨μ, hμ⟩ := exists_P_ne_zero R
  obtain ⟨y, hy⟩ : ∃ y, P (twist R μ) y ≠ 0 := by
    by_contra k
    push_neg at k
    exact hμ (ContinuousLinearMap.ext k)
  set w := P (twist R μ) y
  have e1 : P (twist R μ) w = (cf 0 0 : ℂ) • w := by
    have r := reproducing (twist R μ) 0 le_rfl y
    rw [(twist R μ).V_zero, (twist R μ).T_zero] at r
    exact r
  have tV : ∀ u x, J ((twist R μ).V u x) = (twist R' μ).V u (J x) := fun u x => by
    rw [twist_V, twist_V, ContinuousLinearMap.map_smul, jV]
  have e2 : P (twist R' μ) (J w) = (cf 0 0 : ℂ) • J w := by
    rw [← J_P (R := twist R μ) (R' := twist R' μ) jT tV, e1, ContinuousLinearMap.map_smul]
  have nw : (0 : ℝ) < ‖w‖ ^ 2 := by positivity
  set c : ℝ := ‖J w‖ ^ 2 / ‖w‖ ^ 2
  set v := orb (twist R μ) w
  have d : Dense (Submodule.span ℂ (range v) : Set H) := irred_cyclic _ (irred_twist ir μ) hy
  have jo : ∀ i, J (v i) = orb (twist R' μ) (J w) i := fun i => by
    show J ((twist R μ).V i.1 (R.T i.2 w)) = (twist R' μ).V i.1 (R'.T i.2 (J w))
    rw [tV, jT _ i.2.2]
  have sq : (inner (J w) (J w) : ℂ) = c * inner w w := by
    have a1 : (inner (J w) (J w) : ℂ) = ((‖J w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have a2 : (inner w w : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [a1, a2, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (div_mul_cancel₀ _ nw.ne').symm
  have g : ∀ i j, (inner (J (v i)) (J (v j)) : ℂ) = c * inner (v i) (v j) := fun i j => by
    have p := add_nonneg (mul_nonneg (Real.exp_pos (-(j.1 - i.1))).le i.2.2) j.2.2
    rw [jo, jo, orb_gram, orb_gram, eig e2 p, eig e1 p, sq]
    ring
  have s1 : ∀ i y, (inner (J (v i)) (J y) : ℂ) = c * inner (v i) y := fun i y => by
    have q := dense_eq d (A := (innerSL ℂ (J (v i))).comp J) (C := (c : ℂ) • innerSL ℂ (v i)) fun j => g i j
    exact congrArg (fun A : H →L[ℂ] ℂ => A y) q
  have s2 : ∀ x y, (inner (J x) (J y) : ℂ) = c * inner x y := fun x y => by
    have q := dense_eq d (A := (innerSL ℂ (J x)).comp J) (C := (c : ℂ) • innerSL ℂ x) fun i => by
      show (inner (J x) (J (v i)) : ℂ) = c * inner x (v i)
      rw [← inner_conj_symm, s1, map_mul, Complex.conj_ofReal, inner_conj_symm]
    exact congrArg (fun A : H →L[ℂ] ℂ => A y) q
  refine ⟨c, lt_of_le_of_ne (div_nonneg (sq_nonneg _) nw.le) fun h => hx0 ?_, s2⟩
  have k := s2 x0 x0
  rw [← h, Complex.ofReal_zero, zero_mul] at k
  exact inner_self_eq_zero.mp k

end CFT.PhysInner
