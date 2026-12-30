/-
  IX.34 の 5 段目(後半):次数 = (1/4π)∫∫ g·(∂_x g × ∂_y g) dx dy

  純虚の四元数 u, a, b を 3 次元のベクトルと見ると、u·(a × b) = −Re(u a b)(`triple_eq`)。
  g : ℝ² → S² を C² 級で、単位正方形の縁で i とする。
    * curl_eq:Q を g の持ち上げとし、a_v = ⟨Q i, ∂_v Q⟩ とおくと、∂_x a_y − ∂_y a_x = −(1/2) g·(∂_x g × ∂_y g)
    * degree_integral:∫₀¹∫₀¹ g·(∂_x g × ∂_y g) dy dx = 4π k(k は次数)
  k は、g を正方形に制限して外を射影で延ばしたもの(外では i)の `Deg` で、deg_unique により一つに決まる。
  仮定は「g は ℝ² 全体で C² 級で S² に値をとる」。閉じた正方形の上だけで C² 級の写像を延ばす段は含まない。
  向きの約束:正方形は (x, y) の順、球面は (i, j, k) を右手系とした外向き。
  証明は、Stokes の定理(正方形の発散定理)で縁の積分に直し、x = 1 の辺での Q = e^{−iθ} の θ(1) = 2πk を読む。
-/
import CFT.Quantum.HopfSmoothLift
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.HopfDeg

open Quaternion Set MeasureTheory
open scoped RealInnerProductSpace Topology

/-! ### 点ごとの代数 -/

/-- u·(a × b)(純虚の部分の三重積) -/
def triple (u a b : ℍ[ℝ]) : ℝ :=
  u.imI * (a.imJ * b.imK - a.imK * b.imJ) + u.imJ * (a.imK * b.imI - a.imI * b.imK)
    + u.imK * (a.imI * b.imJ - a.imJ * b.imI)

theorem triple_eq {u a b : ℍ[ℝ]} (hu : u.re = 0) (ha : a.re = 0) (hb : b.re = 0) :
    triple u a b = -(u * a * b).re := by
  simp [triple, hu, ha, hb]; ring

theorem inner_eq (a b : ℍ[ℝ]) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp

/-- 単位四元数の共役は、実部を変えない -/
theorem conj_re {Q : ℍ[ℝ]} (h : star Q * Q = 1) (X : ℍ[ℝ]) : (Q * X * star Q).re = X.re := by
  have h1 : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := by intro a b; simp; ring
  rw [h1, ← mul_assoc, h, one_mul]

/-- 持ち上げの微分と三重積。A, B は Q の、gA, gB は g の微分 -/
theorem pointwise {Q A B g gA gB : ℍ[ℝ]} (h1 : star Q * Q = 1) (h2 : Q * star Q = 1)
    (hg : Q * qi = g * Q) (hA : A * qi = gA * Q + g * A) (hB : B * qi = gB * Q + g * B)
    (oA : (star Q * A).re = 0) (oB : (star Q * B).re = 0) :
    ⟪A * qi, B⟫ - ⟪B * qi, A⟫ = -(1 / 2) * triple g gA gB := by
  set u := star Q * A with hu
  set v := star Q * B with hv
  have eA : A = Q * u := by rw [hu, ← mul_assoc, h2, one_mul]
  have eB : B = Q * v := by rw [hv, ← mul_assoc, h2, one_mul]
  clear_value u v
  have eg : g = Q * qi * star Q := by rw [hg, mul_assoc, h2, mul_one]
  have ed : ∀ {C w gC : ℍ[ℝ]}, C = Q * w → C * qi = gC * Q + g * C →
      gC = Q * (w * qi - qi * w) * star Q := by
    intro C w gC e h
    have h3 : gC * Q = Q * (w * qi - qi * w) := by
      have h4 : gC * Q = C * qi - g * C := eq_sub_of_add_eq h.symm
      rw [h4, e, eg]
      calc Q * w * qi - Q * qi * star Q * (Q * w)
          = Q * w * qi - Q * qi * (star Q * Q) * w := by simp only [mul_assoc]
        _ = _ := by rw [h1, mul_one, mul_sub]; simp only [mul_assoc]
    rw [← h3, mul_assoc, h2, mul_one]
  have hgA := ed eA hA
  have hgB := ed eB hB
  have r0 : g.re = 0 := by rw [eg, conj_re h1]; simp [qi]
  have rA : gA.re = 0 := by rw [hgA, conj_re h1]; simp [qi]
  have rB : gB.re = 0 := by rw [hgB, conj_re h1]; simp [qi]
  have ht : triple g gA gB = -(qi * (u * qi - qi * u) * (v * qi - qi * v)).re := by
    rw [triple_eq r0 rA rB, ← conj_re h1 (qi * (u * qi - qi * u) * (v * qi - qi * v))]
    congr 2
    rw [eg, hgA, hgB]
    calc Q * qi * star Q * (Q * (u * qi - qi * u) * star Q) * (Q * (v * qi - qi * v) * star Q)
        = Q * qi * (star Q * Q) * (u * qi - qi * u) * (star Q * Q) * (v * qi - qi * v) * star Q := by
          simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc, mul_one, one_mul]
  have hi : ∀ a b : ℍ[ℝ], ⟪Q * a, Q * b⟫ = ⟪a, b⟫ := by
    intro a b
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul,
      show Q * a * (star b * star Q) = Q * (a * star b) * star Q by simp only [mul_assoc], conj_re h1]
  rw [ht, eA, eB, mul_assoc, mul_assoc, hi, hi, inner_eq, inner_eq]
  simp [qi, oA, oB]
  ring

/-- i と可換な単位元の動く向きは Q i の実数倍 -/
theorem comm_velocity {Q A : ℍ[ℝ]} (hQ : Q * qi = qi * Q) (hA : A * qi = qi * A) (hn : ‖Q‖ = 1)
    (ho : ⟪Q, A⟫ = 0) : A = ⟪Q * qi, A⟫ • (Q * qi) := by
  obtain ⟨q1, q2⟩ := comm_qi hQ
  obtain ⟨a1, a2⟩ := comm_qi hA
  have h := Quaternion.normSq_eq_norm_mul_self Q
  rw [Quaternion.normSq_def', q1, q2, hn] at h
  rw [inner_eq, q1, q2] at ho
  rw [inner_eq]
  ext
  · simp [qi, q1, q2, a1, a2]; linear_combination -A.re * h + Q.re * ho
  · simp [qi, q1, q2, a1, a2]; linear_combination -A.imI * h + Q.imI * ho
  · simp [qi, q1, q2, a1, a2]
  · simp [qi, q1, q2, a1, a2]

theorem hasDerivAt_em (a : ℝ) : HasDerivAt em (-(em a * qi)) a := by
  have h : em = fun θ => Real.cos θ • (1 : ℍ[ℝ]) + (-Real.sin θ) • qi := by
    funext θ; unfold em qi; ext <;> simp
  have h1 : HasDerivAt (fun θ => Real.cos θ • (1 : ℍ[ℝ]) + (-Real.sin θ) • qi)
      ((-Real.sin a) • (1 : ℍ[ℝ]) + (-Real.cos a) • qi) a :=
    ((Real.hasDerivAt_cos a).smul_const _).add ((Real.hasDerivAt_sin a).neg.smul_const _)
  rw [h]
  convert h1 using 1
  unfold qi; ext <;> simp

/-! ### 積分 -/

/-- 開区間で等しければ積分も等しい -/
theorem integral_congr_open {f g : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- g·(∂_x g × ∂_y g) -/
noncomputable def dens (g : ℝ × ℝ → ℍ[ℝ]) (z : ℝ × ℝ) : ℝ :=
  triple (g z) (fderiv ℝ g z (1, 0)) (fderiv ℝ g z (0, 1))

section main

variable {g Q : ℝ × ℝ → ℍ[ℝ]} {O : Set (ℝ × ℝ)}

/-- 接続の回転は −(1/2) g·(∂_x g × ∂_y g)(正方形の内部) -/
theorem curl_eq (hg : ContDiff ℝ 2 g) (hO : IsOpen O) (hsq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ O)
    (hQ : ContDiffOn ℝ 2 Q O) (hn : ∀ z ∈ O, ‖Q z‖ = 1)
    (he : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q z * qi = g z * Q z)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    fderiv ℝ (fun w => ⟪Q w * qi, fderiv ℝ Q w (0, 1)⟫) z (1, 0)
      + fderiv ℝ (fun w => -⟪Q w * qi, fderiv ℝ Q w (1, 0)⟫) z (0, 1) = -(1 / 2) * dens g z := by
  have hzs : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hzO := hsq hzs
  have hOn : O ∈ 𝓝 z := hO.mem_nhds hzO
  have hQz : ContDiffAt ℝ 2 Q z := hQ.contDiffAt hOn
  have dQ : DifferentiableAt ℝ Q z := hQz.differentiableAt (by norm_num)
  have dg : DifferentiableAt ℝ g z := hg.contDiffAt.differentiableAt (by norm_num)
  have dF : DifferentiableAt ℝ (fderiv ℝ Q) z :=
    ((hQ.fderiv_of_isOpen hO (m := 1) (by norm_num)).contDiffAt hOn).differentiableAt (by norm_num)
  have dFv : ∀ v, DifferentiableAt ℝ (fun w => fderiv ℝ Q w v) z := fun v =>
    dF.clm_apply (differentiableAt_const v)
  have dQi : DifferentiableAt ℝ (fun w => Q w * qi) z := dQ.mul_const qi
  have eQi : ∀ v, fderiv ℝ (fun w => Q w * qi) z v = fderiv ℝ Q z v * qi := by
    intro v
    have h : HasFDerivAt (fun w => Q w * qi) _ z := dQ.hasFDerivAt.mul_const' qi
    rw [h.fderiv]; simp
  have e2 : ∀ v w, fderiv ℝ (fun x => fderiv ℝ Q x v) z w = fderiv ℝ (fderiv ℝ Q) z w v := by
    intro v w
    have h : HasFDerivAt (fun x => fderiv ℝ Q x v) _ z :=
      dF.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    rw [h.fderiv]; simp
  have hsymm : fderiv ℝ (fderiv ℝ Q) z (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ Q) z (0, 1) (1, 0) :=
    hQz.isSymmSndFDerivAt (by simp) _ _
  have hneg : fderiv ℝ (fun w => -⟪Q w * qi, fderiv ℝ Q w (1, 0)⟫) z (0, 1)
      = -fderiv ℝ (fun w => ⟪Q w * qi, fderiv ℝ Q w (1, 0)⟫) z (0, 1) := by
    rw [fderiv_neg]; rfl
  rw [hneg, fderiv_inner_apply ℝ dQi (dFv _), fderiv_inner_apply ℝ dQi (dFv _), eQi, eQi, e2, e2,
    hsymm]
  -- 長さ 1 と Q i = g Q を微分する
  have hs1 : star (Q z) * Q z = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn z hzO]; simp
  have hs2 : Q z * star (Q z) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn z hzO]; simp
  have ho : ∀ v, (star (Q z) * fderiv ℝ Q z v).re = 0 := by
    intro v
    have h : (fun w => ⟪Q w, Q w⟫) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hOn] with w hw
      rw [real_inner_self_eq_norm_sq, hn w hw, one_pow]
    have h3 := fderiv_inner_apply ℝ dQ dQ v
    rw [h.fderiv_eq] at h3
    simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at h3
    rw [inner_eq, inner_eq] at h3
    simp
    linarith
  have hd : ∀ v, fderiv ℝ Q z v * qi = fderiv ℝ g z v * Q z + g z * fderiv ℝ Q z v := by
    intro v
    have h : (fun w => Q w * qi) =ᶠ[𝓝 z] fun w => g w * Q w := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with w hw
      exact he w ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    have h3 : HasFDerivAt (fun w => g w * Q w) _ z := dg.hasFDerivAt.mul' dQ.hasFDerivAt
    rw [← eQi, h.fderiv_eq, h3.fderiv]
    simp [add_comm]
  have hp := pointwise hs1 hs2 (he z hzs) (hd (1, 0)) (hd (0, 1)) (ho _) (ho _)
  unfold dens
  linarith

/-- 値が一定の辺に沿った微分は 0 -/
theorem deriv_edge {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hO : IsOpen O) (hQ : ContDiffOn ℝ 2 Q O)
    (hc : ∀ t, HasDerivAt c v t) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hcO : c t ∈ O)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, Q (c s) = 1) : fderiv ℝ Q (c t) v = 0 := by
  have dQ : DifferentiableAt ℝ Q (c t) :=
    (hQ.contDiffAt (hO.mem_nhds hcO)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s => Q (c s)) (fderiv ℝ Q (c t) v) t :=
    dQ.hasFDerivAt.comp_hasDerivAt t (hc t)
  have h3 : (fun s => Q (c s)) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact h1 s (Ioo_subset_Icc_self hs)
  exact h2.unique ((hasDerivAt_const t (1 : ℍ[ℝ])).congr_of_eventuallyEq h3)

/-- **次数の積分公式** -/
theorem degree_integral (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = qi ∧ g (1, t) = qi ∧ g (t, 0) = qi ∧ g (t, 1) = qi) :
    ∃ k : ℤ, Deg (fun x y => g (pj x, pj y)) k
      ∧ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, dens g (x, y) = 4 * Real.pi * k := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨O, Q, hO, hsq, hQ, hn, he, h1⟩ := exists_smooth_lift hg hS fun t ht =>
    ⟨(hb t ht).1, (hb t ht).2.2.1, (hb t ht).2.2.2⟩
  let f : ℝ × ℝ → ℝ := fun w => ⟪Q w * qi, fderiv ℝ Q w (0, 1)⟫
  let e : ℝ × ℝ → ℝ := fun w => -⟪Q w * qi, fderiv ℝ Q w (1, 0)⟫
  have hF : ContDiffOn ℝ 1 (fderiv ℝ Q) O := hQ.fderiv_of_isOpen hO (by norm_num)
  have hQi : ContDiffOn ℝ 1 (fun w => Q w * qi) O := (hQ.of_le (by norm_num)).mul contDiffOn_const
  have hf : ContDiffOn ℝ 1 f O := hQi.inner ℝ (hF.clm_apply contDiffOn_const)
  have hE : ContDiffOn ℝ 1 e O := (hQi.inner ℝ (hF.clm_apply contDiffOn_const)).neg
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hin : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ O := fun z hz =>
    hsq ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hdiff : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 F O → ∀ z ∈ O, HasFDerivAt F (fderiv ℝ F z) z :=
    fun hF z hz => ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt
  have hst := integral2_divergence_prod_of_hasFDerivWithinAt_off_countable f e
    (fun z => fderiv ℝ f z) (fun z => fderiv ℝ e z) 0 0 1 1 ∅ countable_empty
    (by rw [hI]; exact hf.continuousOn.mono hsq) (by rw [hI]; exact hE.continuousOn.mono hsq)
    (fun z hz => hdiff hf z (hin (by simpa using hz)))
    (fun z hz => hdiff hE z (hin (by simpa using hz)))
    (by
      rw [hI]
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
      exact (((hf.continuousOn_fderiv_of_isOpen hO le_rfl).mono hsq).clm_apply continuousOn_const).add
        (((hE.continuousOn_fderiv_of_isOpen hO le_rfl).mono hsq).clm_apply continuousOn_const))
  -- 三辺の積分は 0
  have b1 : ∫ x in (0 : ℝ)..1, e (x, 1) = 0 := by
    rw [integral_congr_open (g := fun _ => 0) fun x hx => ?_, intervalIntegral.integral_zero]
    have h := deriv_edge (c := fun s => (s, (1 : ℝ))) (v := (1, 0)) hO hQ
      (fun t => (hasDerivAt_id t).prod (hasDerivAt_const t 1)) hx
      (hsq ⟨Ioo_subset_Icc_self hx, hI1⟩) fun s hs => (h1 s hs).2.2
    show -⟪Q (x, 1) * qi, fderiv ℝ Q (x, 1) (1, 0)⟫ = 0
    rw [h, inner_zero_right, neg_zero]
  have b0 : ∫ x in (0 : ℝ)..1, e (x, 0) = 0 := by
    rw [integral_congr_open (g := fun _ => 0) fun x hx => ?_, intervalIntegral.integral_zero]
    have h := deriv_edge (c := fun s => (s, (0 : ℝ))) (v := (1, 0)) hO hQ
      (fun t => (hasDerivAt_id t).prod (hasDerivAt_const t 0)) hx
      (hsq ⟨Ioo_subset_Icc_self hx, hI0⟩) fun s hs => (h1 s hs).2.1
    show -⟪Q (x, 0) * qi, fderiv ℝ Q (x, 0) (1, 0)⟫ = 0
    rw [h, inner_zero_right, neg_zero]
  have c0 : ∫ y in (0 : ℝ)..1, f (0, y) = 0 := by
    rw [integral_congr_open (g := fun _ => 0) fun y hy => ?_, intervalIntegral.integral_zero]
    have h := deriv_edge (c := fun s => ((0 : ℝ), s)) (v := (0, 1)) hO hQ
      (fun t => (hasDerivAt_const t (0 : ℝ)).prod (hasDerivAt_id t)) hy
      (hsq ⟨hI0, Ioo_subset_Icc_self hy⟩) fun s hs => (h1 s hs).1
    show ⟪Q (0, y) * qi, fderiv ℝ Q (0, y) (0, 1)⟫ = 0
    rw [h, inner_zero_right]
  simp only [b1, b0, c0, sub_zero, zero_add] at hst
  -- x = 1 の辺
  let F : ℝ → ℝ := fun y => f (1, pj y)
  have hpj := continuous_pj
  have hFc : Continuous F := by
    refine hf.continuousOn.comp_continuous (f := fun y : ℝ => ((1 : ℝ), (pj y : ℝ))) (by fun_prop)
      fun y => hsq ⟨hI1, (pj y).2⟩
  let θ : ℝ → ℝ := fun y => -∫ s in (0 : ℝ)..y, F s
  have hθ : ∀ y, HasDerivAt θ (-F y) y := fun y =>
    (intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
      hFc.stronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt).neg
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun y => (hθ y).continuousAt
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hc1 : ∀ y ∈ Icc (0 : ℝ) 1, Q (1, y) * qi = qi * Q (1, y) := by
    intro y hy
    rw [he (1, y) ⟨hI1, hy⟩, (hb y hy).2.1]
  have hline : ∀ y : ℝ, HasDerivAt (fun s => ((1 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) y := fun y =>
    (hasDerivAt_const y (1 : ℝ)).prod (hasDerivAt_id y)
  have hQy : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => Q (1, s)) (fderiv ℝ Q (1, y) (0, 1)) y := by
    intro y hy
    have dQ : DifferentiableAt ℝ Q (1, y) :=
      (hQ.contDiffAt (hO.mem_nhds (hsq ⟨hI1, hy⟩))).differentiableAt (by norm_num)
    exact dQ.hasFDerivAt.comp_hasDerivAt y (hline y)
  have hvel : ∀ y ∈ Ico (0 : ℝ) 1, fderiv ℝ Q (1, y) (0, 1) = f (1, y) • (Q (1, y) * qi) := by
    intro y hy
    have hy' := Ico_subset_Icc_self hy
    refine comm_velocity (hc1 y hy') ?_ (hn _ (hsq ⟨hI1, hy'⟩)) ?_
    · have h := ((hQy y hy').mul_const qi).sub ((hQy y hy').const_mul qi)
      have h2 : HasDerivWithinAt (fun s => Q (1, s) * qi - qi * Q (1, s)) 0 (Ici y) y := by
        refine (hasDerivWithinAt_const y (Ici y) (0 : ℍ[ℝ])).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Icc_mem_nhdsGE_of_mem hy] with s hs
          exact sub_eq_zero.mpr (hc1 s hs)
        · exact sub_eq_zero.mpr (hc1 y hy')
      exact sub_eq_zero.mp ((uniqueDiffOn_Ici y y left_mem_Ici).eq_deriv _ h.hasDerivWithinAt h2)
    · have dQ : DifferentiableAt ℝ Q (1, y) :=
        (hQ.contDiffAt (hO.mem_nhds (hsq ⟨hI1, hy'⟩))).differentiableAt (by norm_num)
      have h : (fun w => ⟪Q w, Q w⟫) =ᶠ[𝓝 ((1 : ℝ), y)] fun _ => (1 : ℝ) := by
        filter_upwards [hO.mem_nhds (hsq ⟨hI1, hy'⟩)] with w hw
        rw [real_inner_self_eq_norm_sq, hn w hw, one_pow]
      have h3 := fderiv_inner_apply ℝ dQ dQ (0, 1)
      rw [h.fderiv_eq] at h3
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at h3
      rw [real_inner_comm (Q (1, y))] at h3
      linarith
  have hW : ∀ y ∈ Icc (0 : ℝ) 1, Q (1, y) * em (-θ y) = 1 := by
    have hk := constant_of_has_deriv_right_zero (f := fun y => Q (1, y) * em (-θ y)) (a := 0) (b := 1)
      (fun y hy => ((hQy y hy).continuousAt.mul
        (continuous_em.comp hθc.neg).continuousAt).continuousWithinAt) ?_
    · intro y hy
      have hky : Q (1, y) * em (-θ y) = Q (1, 0) * em (-θ 0) := hk y hy
      rw [hky, (h1 1 hI1).2.1, hθ0, neg_zero, em_zero, one_mul]
    · intro y hy
      have hy' := Ico_subset_Icc_self hy
      have h2 : HasDerivAt (fun s => em (-θ s)) (F y • -(em (-θ y) * qi)) y := by
        have h3 := (hasDerivAt_em (-θ y)).scomp y (hθ y).neg
        rwa [neg_neg] at h3
      have h4 := (hQy y hy').mul h2
      have hFy : F y = f (1, y) := by show f (1, (pj y : ℝ)) = _; rw [pj_of_mem hy']
      have h5 : fderiv ℝ Q (1, y) (0, 1) * em (-θ y) + Q (1, y) * (F y • -(em (-θ y) * qi)) = 0 := by
        rw [hvel y hy, hFy, smul_mul_assoc, mul_smul_comm, mul_neg, smul_neg, mul_assoc, ← em_comm,
          add_neg_cancel]
      rw [h5] at h4
      exact h4.hasDerivWithinAt
  have hem : ∀ y ∈ Icc (0 : ℝ) 1, Q (1, y) = em (θ y) := by
    intro y hy
    calc Q (1, y) = Q (1, y) * (em (-θ y) * em (θ y)) := by
          rw [← em_add, neg_add_cancel, em_zero, mul_one]
      _ = em (θ y) := by rw [← mul_assoc, hW y hy, one_mul]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ 1 = 2 * Real.pi * k :=
    em_eq_one (by rw [← hem 1 hI1, (h1 1 hI1).2.2])
  refine ⟨k, ⟨fun x y => Q (pj x, pj y), fun y => θ (pj y), ?_, hθc.comp (by fun_prop), ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_⟩
  · exact hQ.continuousOn.comp_continuous (f := fun z : ℝ × ℝ => ((pj z.1 : ℝ), (pj z.2 : ℝ)))
      (by fun_prop) fun z => hsq ⟨(pj z.1).2, (pj z.2).2⟩
  · exact fun x y => hn _ (hsq ⟨(pj x).2, (pj y).2⟩)
  · exact fun x y => he _ ⟨(pj x).2, (pj y).2⟩
  · intro x y h
    show Q ((pj x : ℝ), (pj y : ℝ)) = 1
    rcases h with h | h | h
    · rw [pj_le h]; exact (h1 _ (pj y).2).1
    · rw [pj_le h]; exact (h1 _ (pj x).2).2.1
    · rw [pj_ge h]; exact (h1 _ (pj x).2).2.2
  · intro y
    show Q ((pj 1 : ℝ), (pj y : ℝ)) = _
    rw [pj_ge le_rfl]; exact hem _ (pj y).2
  · show θ (pj 0) = 0
    rw [pj_le le_rfl, hθ0]
  · show θ (pj 1) = _
    rw [pj_ge le_rfl, hk]
  · have hl : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, dens g (x, y)
        = -2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          fderiv ℝ f (x, y) (1, 0) + fderiv ℝ e (x, y) (0, 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr_open fun x hx => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr_open fun y hy => ?_
      have h := curl_eq hg hO hsq hQ hn he (z := (x, y)) ⟨hx, hy⟩
      show dens g (x, y) = -2 * (fderiv ℝ f (x, y) (1, 0) + fderiv ℝ e (x, y) (0, 1))
      rw [show fderiv ℝ f (x, y) (1, 0) + fderiv ℝ e (x, y) (0, 1) = _ from h]; ring
    have hr : ∫ y in (0 : ℝ)..1, f (1, y) = -θ 1 := by
      show _ = - -∫ s in (0 : ℝ)..1, F s
      rw [neg_neg]
      refine integral_congr_open fun y hy => ?_
      show f (1, y) = f (1, (pj y : ℝ))
      rw [pj_of_mem (Ioo_subset_Icc_self hy)]
    rw [hl, hst, hr, hk]; ring

end main

end CFT.HopfDeg -- IX.34
