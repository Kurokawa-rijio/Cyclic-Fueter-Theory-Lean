/-
  XV.13 の部品（C）：W も動かしたときの、U の 1 次の解の形。

  U = 0 の解の上で、U が埋め込みの変数 F₊, F₋（F±′ = e^{φ±/μ}）の点ごとの作用素 K(F₊(y), F₋(y)) で書け、U の密度が
  F₊′F₋′K（重み 1）なら、∂₁A = K となる A をとって J(F₊, F₋) = ∫A(F₊, F₋)F₋′dy とおくと、
    F₊ を ξF₊′ だけ動かした変化は +∫ξF₊′F₋′K、F₋ を ξF₋′ だけ動かした変化は −∫ξF₊′F₋′K（`first_order`）。
  範囲：示すのは J の変分だけ。−J が H₊ = T₊ + U、H₋ = T₋ − U の 1 次の解の、埋め込みによる部分になることは手計算。
  行列要素（複素数の値の関数 K）についての式。K が有限であることは仮定である。手計算では、e^{2ρ} は U = 0 の解の上で
  そのままでは発散し、U を F± の座標で繰り込む必要がある（ここでは扱わない）。
-/
import CFT.Quantum.ShiftMatter

namespace CFT.FirstOrder

open MeasureTheory Set CFT.ShiftMatter

/-- J(F₊, F₋) = ∫A(F₊, F₋)F₋′dy（定義） -/
noncomputable def J (A : ℝ × ℝ → ℂ) (F G G1 : ℝ → ℝ) : ℂ := ∫ y in (0 : ℝ)..1, A (F y, G y) * (G1 y : ℂ)

theorem lin (a b e : ℝ) : HasDerivAt (fun e : ℝ => a + e * b) b e := by
  simpa using ((hasDerivAt_id e).mul_const b).const_add a

/-- 二つの方向の微分が一致する形になる -/
theorem first_order {A : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 1 A) {F F1 G G1 G2 ξ ξ1 : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F1 x) x) (cF : Continuous F1)
    (hG : ∀ x, HasDerivAt G (G1 x) x) (hG1 : ∀ x, HasDerivAt G1 (G2 x) x) (cG : Continuous G2) (hξ : ∀ x, HasDerivAt ξ (ξ1 x) x) (cξ : Continuous ξ1)
    (h0 : ξ 0 = 0) (h1 : ξ 1 = 0) :
    let K : ℝ × ℝ → ℂ := fun p => fderiv ℝ A p (1, 0)
    HasDerivAt (fun e : ℝ => J A (fun x => F x + e * (ξ x * F1 x)) G G1) (∫ y in (0 : ℝ)..1, ((ξ y * F1 y * G1 y : ℝ) : ℂ) * K (F y, G y)) 0 ∧
    HasDerivAt (fun e : ℝ => J A F (fun x => G x + e * (ξ x * G1 x)) (fun x => G1 x + e * (ξ1 x * G1 x + ξ x * G2 x)))
      (-∫ y in (0 : ℝ)..1, ((ξ y * F1 y * G1 y : ℝ) : ℂ) * K (F y, G y)) 0 := by
  intro K
  have ct : ∀ {f f1 : ℝ → ℝ}, (∀ x, HasDerivAt f (f1 x) x) → Continuous f := fun h => continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have c1 := ct hF
  have c2 := ct hG
  have c3 := ct hG1
  have c4 := ct hξ
  have cA := hA.continuous
  have cD : Continuous fun p => fderiv ℝ A p := hA.continuous_fderiv le_rfl
  have dA : ∀ p, HasFDerivAt A (fderiv ℝ A p) p := fun p => (hA.differentiable le_rfl p).hasFDerivAt
  constructor
  · have h := par2 (P := fun e y => A (F y + e * (ξ y * F1 y), G y) * (G1 y : ℂ))
      (P1 := fun e y => fderiv ℝ A (F y + e * (ξ y * F1 y), G y) (ξ y * F1 y, 0) * (G1 y : ℂ)) one_pos
      (fun e _ => (Continuous.continuousOn (by fun_prop))) (fun e _ y _ => ?_) (Continuous.continuousOn ?_)
    · have e0 : (∫ y in (0 : ℝ)..1, ((ξ y * F1 y * G1 y : ℝ) : ℂ) * K (F y, G y))
          = ∫ y in (0 : ℝ)..1, fderiv ℝ A (F y + 0 * (ξ y * F1 y), G y) (ξ y * F1 y, 0) * (G1 y : ℂ) := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        beta_reduce
        rw [zero_mul, add_zero, show ((ξ y * F1 y, 0) : ℝ × ℝ) = (ξ y * F1 y) • ((1 : ℝ), (0 : ℝ)) by simp, _root_.map_smul, Complex.real_smul]
        show _ * fderiv ℝ A (F y, G y) (1, 0) = _
        push_cast
        ring
      rw [e0]
      exact h
    · exact ((dA _).comp_hasDerivAt e ((lin (F y) (ξ y * F1 y) e).prod (hasDerivAt_const e (G y)))).mul_const _
    · exact ((cD.comp (by fun_prop)).clm_apply (by fun_prop)).mul (by fun_prop)
  · have h := par2 (P := fun e y => A (F y, G y + e * (ξ y * G1 y)) * ((G1 y + e * (ξ1 y * G1 y + ξ y * G2 y) : ℝ) : ℂ))
      (P1 := fun e y => fderiv ℝ A (F y, G y + e * (ξ y * G1 y)) (0, ξ y * G1 y) * ((G1 y + e * (ξ1 y * G1 y + ξ y * G2 y) : ℝ) : ℂ)
        + A (F y, G y + e * (ξ y * G1 y)) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ)) one_pos
      (fun e _ => (Continuous.continuousOn (by fun_prop))) (fun e _ y _ => ?_) (Continuous.continuousOn ?_)
    · have t : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => A (F y, G y) * ((ξ y * G1 y : ℝ) : ℂ))
          (fderiv ℝ A (F y, G y) (F1 y, G1 y) * ((ξ y * G1 y : ℝ) : ℂ) + A (F y, G y) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ)) y := fun y _ =>
        ((dA _).comp_hasDerivAt y ((hF y).prod (hG y))).mul ((hξ y).mul (hG1 y)).ofReal_comp
      have i1 : Continuous fun y => fderiv ℝ A (F y, G y) (F1 y, G1 y) * ((ξ y * G1 y : ℝ) : ℂ) :=
        ((cD.comp (by fun_prop)).clm_apply (by fun_prop)).mul (by fun_prop)
      have i2 : Continuous fun y => A (F y, G y) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ) := by fun_prop
      have I := intervalIntegral.integral_eq_sub_of_hasDerivAt t ((i1.add i2).intervalIntegrable _ _)
      rw [h0, h1] at I
      have i4 : Continuous fun y => ((ξ y * F1 y * G1 y : ℝ) : ℂ) * K (F y, G y) :=
        Continuous.mul (by fun_prop) ((cD.comp (by fun_prop)).clm_apply continuous_const)
      have e0 : (-∫ y in (0 : ℝ)..1, ((ξ y * F1 y * G1 y : ℝ) : ℂ) * K (F y, G y))
          = ∫ y in (0 : ℝ)..1, (fderiv ℝ A (F y, G y + 0 * (ξ y * G1 y)) (0, ξ y * G1 y) * ((G1 y + 0 * (ξ1 y * G1 y + ξ y * G2 y) : ℝ) : ℂ)
            + A (F y, G y + 0 * (ξ y * G1 y)) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ)) := by
        have z : (∫ y in (0 : ℝ)..1, (fderiv ℝ A (F y, G y) (F1 y, G1 y) * ((ξ y * G1 y : ℝ) : ℂ) + A (F y, G y) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ))) = 0 := by
          rw [I]
          simp
        have w : (∫ y in (0 : ℝ)..1, (fderiv ℝ A (F y, G y + 0 * (ξ y * G1 y)) (0, ξ y * G1 y) * ((G1 y + 0 * (ξ1 y * G1 y + ξ y * G2 y) : ℝ) : ℂ)
            + A (F y, G y + 0 * (ξ y * G1 y)) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ)))
            = (∫ y in (0 : ℝ)..1, (fderiv ℝ A (F y, G y) (F1 y, G1 y) * ((ξ y * G1 y : ℝ) : ℂ) + A (F y, G y) * ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ)))
              - ∫ y in (0 : ℝ)..1, ((ξ y * F1 y * G1 y : ℝ) : ℂ) * K (F y, G y) := by
          rw [← intervalIntegral.integral_sub ((i1.add i2).intervalIntegrable _ _) (i4.intervalIntegrable _ _)]
          refine intervalIntegral.integral_congr fun y _ => ?_
          beta_reduce
          rw [zero_mul, add_zero, zero_mul, add_zero]
          have a1 : fderiv ℝ A (F y, G y) (F1 y, G1 y) = F1 y * fderiv ℝ A (F y, G y) (1, 0) + G1 y * fderiv ℝ A (F y, G y) (0, 1) := by
            rw [show ((F1 y, G1 y) : ℝ × ℝ) = F1 y • ((1 : ℝ), (0 : ℝ)) + G1 y • ((0 : ℝ), (1 : ℝ)) by simp, map_add, _root_.map_smul, _root_.map_smul,
              Complex.real_smul, Complex.real_smul]
          have a2 : fderiv ℝ A (F y, G y) (0, ξ y * G1 y) = ((ξ y * G1 y : ℝ) : ℂ) * fderiv ℝ A (F y, G y) (0, 1) := by
            rw [show ((0, ξ y * G1 y) : ℝ × ℝ) = (ξ y * G1 y) • ((0 : ℝ), (1 : ℝ)) by simp, _root_.map_smul, Complex.real_smul]
          rw [a1, a2]
          show _ = _ - _ * fderiv ℝ A (F y, G y) (1, 0)
          push_cast
          ring
        rw [w, z, zero_sub]
      rw [e0]
      exact h
    · have l2 : HasDerivAt (fun e : ℝ => ((G1 y + e * (ξ1 y * G1 y + ξ y * G2 y) : ℝ) : ℂ)) ((ξ1 y * G1 y + ξ y * G2 y : ℝ) : ℂ) e := (lin _ _ e).ofReal_comp
      exact ((dA _).comp_hasDerivAt e ((hasDerivAt_const e (F y)).prod (lin (G y) (ξ y * G1 y) e))).mul l2
    · exact (((cD.comp (by fun_prop)).clm_apply (by fun_prop)).mul (by fun_prop)).add (by fun_prop)

end CFT.FirstOrder
