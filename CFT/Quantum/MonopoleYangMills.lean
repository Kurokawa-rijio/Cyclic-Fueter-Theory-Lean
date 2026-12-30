/-
  XI.7-B の 2 段目の続き:Prasad–Sommerfield 解は 2 階の Yang–Mills–Higgs の方程式をみたす

  (D_i φ)^a = δ_ia α(r²) + x_i x_a β(r²)、α = (1 − sP)Q、β = 2Q' + PQ(s = r²)と書くと、
  方程式は s ≥ 0 での二つの恒等式になる。
    J1:2α' + 4β + 2sβ' + 2Pα = 0
    J2:2α' − β + P(α + sβ) + Qα = 0

  定理:
    * fieldF_eq:F_ij^a = −Σ_k ε_ijk (D_k φ)^a
    * idJ1, idJ2:上の恒等式(s ≥ 0)
    * higgs_equation:Σ_i (D_i D_i φ)^a = 0 が ℝ³ のすべての点で成り立つ
    * yang_mills:Σ_j (D_j F_ij)^a = ε_abc (D_i φ)^b φ^c が ℝ³ のすべての点で成り立つ
  これはエネルギー ∫ (1/4) F_ij^a F_ij^a + (1/2) (D_i φ)^a (D_i φ)^a の停留の条件にあたる
  (停留の条件からこの式を導くところは、ここでは証明していない)。

  断り:平坦な ℝ³、時間によらない場、Higgs のポテンシャルが 0、結合定数と Higgs の遠方の値は 1。
  重力は入っていない。
-/
import CFT.Quantum.MonopoleField

namespace CFT.PsMonopole

open Filter Topology Set
open scoped ContDiff

/-! ### 動径関数の恒等式 -/

/-- α = (1 − sP)Q -/
noncomputable def alF (s : ℝ) : ℝ := (1 - s * proP s) * proQ s

/-- β = 2Q' + PQ -/
noncomputable def beF (s : ℝ) : ℝ := 2 * proQ1 s + proP s * proQ s

/-- α の微分 -/
noncomputable def alF1 (s : ℝ) : ℝ :=
  -(proP s + s * proP1 s) * proQ s + (1 - s * proP s) * proQ1 s

theorem alF_hasDerivAt {s : ℝ} (hs : 0 ≤ s) : HasDerivAt alF (alF1 s) s := by
  have h := (((hasDerivAt_id' s).mul (proP_hasDerivAt hs)).const_sub 1).mul (proQ_hasDerivAt hs)
  convert h using 1
  unfold alF1; ring

theorem beF_hasDerivAt {s : ℝ} (hs : 0 ≤ s) : HasDerivAt beF (deriv beF s) s := by
  have hT : DifferentiableAt ℝ (serE 1) s := (T_hasDerivAt s).differentiableAt
  have hG : DifferentiableAt ℝ (deriv (serE 1)) s := (G_hasDerivAt s).differentiableAt
  have hG2 : DifferentiableAt ℝ (deriv (deriv (serE 1))) s :=
    G_deriv_contDiff.differentiable (by simp) s
  have h1 : DifferentiableAt ℝ proQ1 s :=
    ((((hG2.const_mul 2).mul hT).sub ((hG.const_mul 2).mul hG))).div (hT.pow 2)
      (pow_ne_zero 2 (T_pos hs).ne')
  exact ((h1.const_mul 2).add ((proP_hasDerivAt hs).differentiableAt.mul
    (proQ_hasDerivAt hs).differentiableAt)).hasDerivAt

/-- α + sβ = 2P − sP² -/
theorem al_be {s : ℝ} (hs : 0 ≤ s) : alF s + s * beF s = 2 * proP s - s * proP s ^ 2 := by
  have h1 := id1 hs
  have h2 := id2 hs
  unfold alF beF
  linear_combination -h1 + s * h2

/-- その微分 -/
theorem al_be_deriv {s : ℝ} (hs : 0 ≤ s) :
    alF1 s + (beF s + s * deriv beF s) = 2 * proP1 s - (proP s ^ 2 + s * (2 * proP s * proP1 s)) := by
  have h1 : HasDerivAt (fun t => alF t + t * beF t) (alF1 s + (1 * beF s + s * deriv beF s)) s :=
    (alF_hasDerivAt hs).add ((hasDerivAt_id' s).mul (beF_hasDerivAt hs))
  have hP := proP_hasDerivAt hs
  have h2 : HasDerivAt (fun t => 2 * proP t - t * proP t ^ 2)
      (2 * proP1 s - (1 * proP s ^ 2 + s * (2 * proP s * proP1 s))) s := by
    have h := (hP.const_mul 2).sub ((hasDerivAt_id' s).mul (hP.pow 2))
    convert h using 1
    norm_num
  have h3 : HasDerivWithinAt (fun t => alF t + t * beF t)
      (2 * proP1 s - (1 * proP s ^ 2 + s * (2 * proP s * proP1 s))) (Ici 0) s :=
    h2.hasDerivWithinAt.congr (fun t ht => al_be ht) (al_be hs)
  have h4 := (uniqueDiffOn_Ici (0 : ℝ) s hs).eq_deriv _ h1.hasDerivWithinAt h3
  linarith

/-- J1(D_i D_i φ = 0 にあたる) -/
theorem idJ1 {s : ℝ} (hs : 0 ≤ s) :
    2 * alF1 s + 4 * beF s + 2 * s * deriv beF s + 2 * proP s * alF s = 0 := by
  have h1 := id1 hs
  have h2 := id2 hs
  have h3 := al_be_deriv hs
  have e1 : alF s = (1 - s * proP s) * proQ s := rfl
  have e2 : beF s = 2 * proQ1 s + proP s * proQ s := rfl
  linear_combination 2 * h3 + 2 * e2 + 2 * h2 + 2 * proP s * e1 - 2 * proP s * h1

/-- J2(fieldF_eq で F を Dφ に直したあとの Σ_j D_j F_ij = [D_i φ, φ] にあたる) -/
theorem idJ2 {s : ℝ} (hs : 0 ≤ s) :
    2 * alF1 s - beF s + proP s * (alF s + s * beF s) + proQ s * alF s = 0 := by
  have h1 := id1 hs
  unfold alF1 beF alF
  linear_combination -proQ s * h1

/-! ### 場の方程式 -/

theorem dphi_eq (i a : Fin 3) :
    covD gauA higgs i a = fun y => ev a i * alF (rsq y) + y i * y a * beF (rsq y) :=
  funext fun y => covD_eq i a y

theorem coord_line (k j : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => (x + t • ev k) j) (ev k j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x j + t * ev k j) (1 * ev k j) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _
  rw [one_mul] at h1
  exact h1

theorem dphi_differentiable (i a : Fin 3) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (covD gauA higgs i a) x := by
  have hr : DifferentiableAt ℝ rsq x := (rsq_contDiff (n := 1)).differentiable le_rfl x
  have h1 : DifferentiableAt ℝ (fun y => alF (rsq y)) x :=
    DifferentiableAt.comp (g := alF) x (alF_hasDerivAt (rsq_nonneg x)).differentiableAt hr
  have h2 : DifferentiableAt ℝ (fun y => beF (rsq y)) x :=
    DifferentiableAt.comp (g := beF) x (beF_hasDerivAt (rsq_nonneg x)).differentiableAt hr
  rw [dphi_eq]
  exact (h1.const_mul _).add (((differentiableAt_apply i x).mul (differentiableAt_apply a x)).mul h2)

/-- Dφ の偏微分 -/
theorem pd_dphi (k i a : Fin 3) (x : Fin 3 → ℝ) :
    pd k (covD gauA higgs i a) x = ev a i * (alF1 (rsq x) * (2 * x k))
      + ((ev k i * x a + x i * ev k a) * beF (rsq x)
        + x i * x a * (deriv beF (rsq x) * (2 * x k))) := by
  have e0 : x + (0 : ℝ) • ev k = x := by simp
  have h1 := (dphi_differentiable i a x).hasFDerivAt.hasLineDerivAt (ev k)
  have hf : HasDerivAt (fun t : ℝ => alF (rsq (x + t • ev k))) (alF1 (rsq x) * (2 * x k)) 0 := by
    refine HasDerivAt.comp (h₂ := alF) 0 ?_ (rsq_line k x)
    rw [e0]; exact alF_hasDerivAt (rsq_nonneg x)
  have hg : HasDerivAt (fun t : ℝ => beF (rsq (x + t • ev k)))
      (deriv beF (rsq x) * (2 * x k)) 0 := by
    refine HasDerivAt.comp (h₂ := beF) 0 ?_ (rsq_line k x)
    rw [e0]; exact beF_hasDerivAt (rsq_nonneg x)
  have h3 := (hf.const_mul (ev a i)).add (((coord_line k i x).mul (coord_line k a x)).mul hg)
  rw [e0] at h3
  have h4 : HasDerivAt (fun t : ℝ => covD gauA higgs i a (x + t • ev k)) _ 0 := h1
  simp only [dphi_eq] at h4
  have h5 := HasDerivAt.unique h4 h3
  simp only [dphi_eq]
  exact h5

/-- F_ij = −F_ji -/
theorem fieldF_antisymm (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (i j a : Fin 3) (x : Fin 3 → ℝ) :
    fieldF A i j a x = -fieldF A j i a x := by
  unfold fieldF
  fin_cases a <;> simp [eps3, Fin.sum_univ_three] <;> ring

/-- F_ij = ε_ijk B_k -/
theorem fieldF_magB (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (i j a : Fin 3) (x : Fin 3 → ℝ) :
    fieldF A i j a x = ∑ k, eps3 i j k * magB A k a x := by
  have h00 := fieldF_antisymm A 0 0 a x
  have h11 := fieldF_antisymm A 1 1 a x
  have h22 := fieldF_antisymm A 2 2 a x
  have h01 := fieldF_antisymm A 0 1 a x
  have h02 := fieldF_antisymm A 0 2 a x
  have h12 := fieldF_antisymm A 1 2 a x
  unfold magB
  fin_cases i <;> fin_cases j <;> simp [eps3, Fin.sum_univ_three] <;> linarith

/-- F_ij^a = −Σ_k ε_ijk (D_k φ)^a -/
theorem fieldF_eq (i j a : Fin 3) :
    fieldF gauA i j a = fun y => ∑ k, -eps3 i j k * covD gauA higgs k a y := by
  funext y
  rw [fieldF_magB]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bogomolny]; ring

theorem pd_fieldF (l i j a : Fin 3) (x : Fin 3 → ℝ) :
    pd l (fieldF gauA i j a) x = ∑ k, -eps3 i j k * pd l (covD gauA higgs k a) x := by
  have h : HasFDerivAt (fun y => ∑ k, -eps3 i j k * covD gauA higgs k a y)
      (∑ k, -eps3 i j k • fderiv ℝ (covD gauA higgs k a) x) x :=
    HasFDerivAt.sum fun k _ => (dphi_differentiable k a x).hasFDerivAt.const_mul _
  rw [fieldF_eq, pd, h.fderiv]
  simp [pd, ContinuousLinearMap.sum_apply]

/-- Higgs の方程式 Σ_i D_i D_i φ = 0(ℝ³ のすべての点) -/
theorem higgs_equation (a : Fin 3) (x : Fin 3 → ℝ) :
    ∑ i, covD gauA (fun b => covD gauA higgs i b) i a x = 0 := by
  have hJ := idJ1 (rsq_nonneg x)
  have e : ∑ i, covD gauA (fun b => covD gauA higgs i b) i a x
      = x a * (2 * alF1 (rsq x) + 4 * beF (rsq x) + 2 * rsq x * deriv beF (rsq x)
        + 2 * proP (rsq x) * alF (rsq x)) := by
    have e1 : ∀ i, covD gauA (fun b => covD gauA higgs i b) i a x
        = pd i (covD gauA higgs i a) x
          + ∑ b, ∑ c, eps3 a b c * gauA i b x * covD gauA higgs i c x := fun i => rfl
    simp only [e1, pd_dphi]
    simp only [dphi_eq, gauA]
    generalize proP (rsq x) = P
    generalize alF (rsq x) = al
    generalize alF1 (rsq x) = al1
    generalize beF (rsq x) = be
    generalize deriv beF (rsq x) = be1
    unfold rsq
    fin_cases a <;> simp [eps3, ev_apply, Fin.sum_univ_three] <;> ring
  rw [e, hJ, mul_zero]

/-- Yang–Mills の方程式 Σ_j D_j F_ij = [D_i φ, φ](ℝ³ のすべての点。[X, Y]^a = ε_abc X^b Y^c) -/
theorem yang_mills (i a : Fin 3) (x : Fin 3 → ℝ) :
    ∑ j, covD gauA (fun b => fieldF gauA i j b) j a x
      = ∑ b, ∑ c, eps3 a b c * covD gauA higgs i b x * higgs c x := by
  have hJ := idJ2 (rsq_nonneg x)
  have e : ∑ j, covD gauA (fun b => fieldF gauA i j b) j a x
      - ∑ b, ∑ c, eps3 a b c * covD gauA higgs i b x * higgs c x
      = (∑ j, eps3 i a j * x j) * (2 * alF1 (rsq x) - beF (rsq x)
        + proP (rsq x) * (alF (rsq x) + rsq x * beF (rsq x)) + proQ (rsq x) * alF (rsq x)) := by
    have e1 : ∀ j, covD gauA (fun b => fieldF gauA i j b) j a x
        = pd j (fieldF gauA i j a) x
          + ∑ b, ∑ c, eps3 a b c * gauA j b x * fieldF gauA i j c x := fun j => rfl
    simp only [e1, pd_fieldF, pd_dphi]
    simp only [fieldF_eq, dphi_eq, gauA, higgs]
    generalize proP (rsq x) = P
    generalize proQ (rsq x) = Q
    generalize alF (rsq x) = al
    generalize alF1 (rsq x) = al1
    generalize beF (rsq x) = be
    generalize deriv beF (rsq x) = be1
    unfold rsq
    fin_cases i <;> fin_cases a <;> simp [eps3, ev_apply, Fin.sum_univ_three] <;> ring
  rw [hJ, mul_zero] at e
  linarith

end CFT.PsMonopole
