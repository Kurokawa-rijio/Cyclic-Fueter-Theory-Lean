/-
  閉じ込めの演算子 H = −d²/dx² + q の最大の定義域の上での対称性。

  * `gT_regular`：g が連続で L² に入るとき、F(x) = ∫G(x, y)g(y)dy は −F″ + qF = g をみたす。
  * `domain_inverse`：χ が C² 級で χ と −χ″ + qχ がともに L² に入れば、χ(x) = ∫G(x, y)(−χ″ + qχ)(y)dy。
  * `domain_symm`：そのような χ と固有関数 φ（φ″ = (q − c)φ）について ∫(−χ″ + qχ)φ = c∫χφ。
-/
import CFT.Foundations.ConfiningSpectrum

set_option maxHeartbeats 3000000

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CFT.LinearOde -- 再

variable {q u u' : ℝ → ℝ}

/-- 定理（重）：F(x) = ∫G(x, y)g(y)dy は F″ = qF − g -/
theorem gT_regular (hq : Conf q) (h : Dec q u u') {g : ℝ → ℝ} (cg : Continuous g) (mg : Memℒp g 2 (volume : Measure ℝ)) :
    ∃ F' : ℝ → ℝ, ∀ x, HasDerivAt (fun x => ∫ y, green u u' x y * g y) (F' x) x ∧
      HasDerivAt F' (q x * (∫ y, green u u' x y * g y) - g x) x := by
  have hW := (h.wr_pos hq.one_le).ne'
  have ae : (mg.toLp g : ℝ → ℝ) =ᵐ[volume] g := mg.coeFn_toLp
  let P : ℝ → ℝ := fun x => ∫ y in Iic x, u (-y) * g y
  let Q : ℝ → ℝ := fun x => ∫ y in Ioi x, u y * g y
  have iP : ∀ x, IntegrableOn (fun y => u (-y) * g y) (Iic x) := fun x =>
    (memℒp_left hq h (mg.toLp g) x).congr (ae_restrict_of_ae (by filter_upwards [ae] with y hy; rw [hy]))
  have iQ : ∀ x, IntegrableOn (fun y => u y * g y) (Ioi x) := fun x =>
    (memℒp_right hq h (mg.toLp g) x).congr (ae_restrict_of_ae (by filter_upwards [ae] with y hy; rw [hy]))
  have i1 : ∀ x, Integrable fun y => green u u' x y * g y := fun x =>
    (gr_mul_int hq h (mg.toLp g) x).congr (by filter_upwards [ae] with y hy; rw [hy])
  have cu := h.cont
  have cP : Continuous fun y => u (-y) * g y := (cu.comp continuous_neg).mul cg
  have cQ : Continuous fun y => u y * g y := cu.mul cg
  have dP : ∀ x, HasDerivAt P (u (-x) * g x) x := by
    intro x
    have e : P = fun x => P 0 + ∫ y in (0 : ℝ)..x, u (-y) * g y := funext fun x => by
      rw [← intervalIntegral.integral_Iic_sub_Iic (iP 0) (iP x)]
      show P x = P 0 + (P x - P 0)
      ring
    rw [e]
    exact ((cP.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  have dQ : ∀ x, HasDerivAt Q (-(u x * g x)) x := by
    intro x
    have hI : ∀ x, (∫ y in (0 : ℝ)..x, u y * g y) = Q 0 - Q x := by
      intro x
      have k : ∀ a b, a ≤ b → ∫ y in a..b, u y * g y = Q a - Q b := by
        intro a b hab
        rw [intervalIntegral.integral_of_le hab]
        have s := setIntegral_union (μ := volume) (f := fun y => u y * g y) (Ioc_disjoint_Ioi le_rfl : Disjoint (Ioc a b) (Ioi b))
          measurableSet_Ioi ((iQ a).mono_set Ioc_subset_Ioi_self) (iQ b)
        rw [Ioc_union_Ioi_eq_Ioi hab] at s
        show _ = (∫ y in Ioi a, u y * g y) - ∫ y in Ioi b, u y * g y
        rw [s]
        ring
      rcases le_total 0 x with hx | hx
      · exact k 0 x hx
      · rw [intervalIntegral.integral_symm, k x 0 hx]
        ring
    have e : Q = fun x => Q 0 - ∫ y in (0 : ℝ)..x, u y * g y := funext fun x => by
      rw [hI]
      ring
    rw [e]
    exact ((cQ.integral_hasStrictDerivAt 0 x).hasDerivAt).const_sub _
  have eF : ∀ x, ∫ y, green u u' x y * g y = (u x * P x + u (-x) * Q x) / wr u u' := by
    intro x
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := x) (i1 x).integrableOn (i1 x).integrableOn, add_div]
    congr 1
    · rw [mul_comm (u x), mul_div_assoc, mul_comm, ← integral_mul_left]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      show green u u' x y * g y = u x / wr u u' * (u (-y) * g y)
      rw [green_left hy]
      ring
    · rw [mul_comm (u (-x)), mul_div_assoc, mul_comm, ← integral_mul_left]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      show green u u' x y * g y = u (-x) / wr u u' * (u y * g y)
      rw [green_right (le_of_lt hy)]
      ring
  have hr := h.sol.reflect hq.even
  refine ⟨fun x => (u' x * P x + -u' (-x) * Q x) / wr u u', fun x => ⟨?_, ?_⟩⟩
  · have d := (((h.sol x).1.mul (dP x)).add ((hr x).1.mul (dQ x))).div_const (wr u u')
    refine (d.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall eF)
    ring
  · have d := (((h.sol x).2.mul (dP x)).add ((hr x).2.mul (dQ x))).div_const (wr u u')
    refine d.congr_deriv ?_
    have w := h.wr_eq hq.even x
    have e2 : q x * u x * P x + u' x * (u (-x) * g x) + (q x * u (-x) * Q x + -u' (-x) * -(u x * g x))
        = q x * (u x * P x + u (-x) * Q x) - wr u u' * g x := by
      rw [← w]
      ring
    show (q x * u x * P x + u' x * (u (-x) * g x) + (q x * u (-x) * Q x + -u' (-x) * -(u x * g x))) / wr u u' = _
    rw [e2, sub_div, mul_div_cancel_left₀ _ hW, mul_div_assoc, eF x]

/-- 補題（重）：q ≥ 1 のとき w″ = q w の L² の解は 0 だけ -/
theorem l2_zero (hq : Conf q) {v w : ℝ → ℝ} (hs : IsSol q v w) (hI : Integrable fun x => v x ^ 2) : ∀ x, v x = 0 := by
  have main : ∀ {v w : ℝ → ℝ}, IsSol q v w → (Integrable fun x => v x ^ 2) → ∀ b, v b * w b ≤ 0 := by
    intro v w hs hI b
    by_contra hn
    push_neg at hn
    -- 符号をそろえる
    have key : ∀ {v w : ℝ → ℝ}, IsSol q v w → (Integrable fun x => v x ^ 2) → 0 < v b → 0 ≤ w b → False := by
      intro v w hs hI h1 h2
      have g := growth hs (fun x _ => hq.one_le x) h1 h2
      have i3 : IntegrableOn (fun _ : ℝ => v b ^ 2) (Ici b) := by
        refine Integrable.mono' hI.integrableOn aestronglyMeasurable_const ?_
        refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left h1.le ((le_mul_of_one_le_right h1.le (Real.one_le_cosh _)).trans (g x hx).1) 2
      rw [integrableOn_const] at i3
      rcases i3 with i3 | i3
      · exact (pow_pos h1 2).ne' i3
      · rw [Real.volume_Ici] at i3
        exact lt_irrefl _ i3
    rcases lt_trichotomy (v b) 0 with h1 | h1 | h1
    · refine key (v := fun x => -v x) (w := fun x => -w x) (fun x => ⟨(hs x).1.neg, (hs x).2.neg.congr_deriv (by ring)⟩)
        (hI.congr (Eventually.of_forall fun x => by show v x ^ 2 = (-v x) ^ 2; ring)) (neg_pos.2 h1) ?_
      exact neg_nonneg.2 (neg_of_mul_pos_right hn h1.le |>.le)
    · rw [h1, zero_mul] at hn
      exact lt_irrefl _ hn
    · exact key hs hI h1 (pos_of_mul_pos_of_pos hn h1).le
  have h1 := main hs hI
  have h2 : ∀ b, 0 ≤ v b * w b := by
    intro b
    have hI' : Integrable fun x => v (-x) ^ 2 := hI.comp_neg
    have k : v (- -b) * -w (- -b) ≤ 0 := main (hs.reflect hq.even) hI' (-b)
    rw [neg_neg] at k
    linarith
  have h3 : (fun x => v x * w x) = fun _ => 0 := funext fun x => le_antisymm (h1 x) (h2 x)
  intro x
  have d := (hs x).1.mul (hs x).2
  have d' : HasDerivAt (fun x => v x * w x) (w x * w x + v x * (q x * v x)) x := d
  rw [h3] at d'
  have k := d'.unique (hasDerivAt_const x (0 : ℝ))
  have hp := hq.one_le x
  have k2 : v x * v x ≤ 0 := by nlinarith [mul_self_nonneg (w x), mul_nonneg (sub_nonneg.2 hp) (mul_self_nonneg (v x))]
  exact mul_self_eq_zero.1 (le_antisymm k2 (mul_self_nonneg _))
where
  pos_of_mul_pos_of_pos {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left ha).1 h
  neg_of_mul_pos_right {a b : ℝ} (h : 0 < a * b) (ha : a ≤ 0) : b < 0 := by
    by_contra hn
    push_neg at hn
    exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg ha hn))

/-- 定理（重）：χ が C² 級で、χ と g = −χ″ + qχ が L² に入れば χ(x) = ∫G(x, y)g(y)dy -/
theorem domain_inverse (hq : Conf q) (h : Dec q u u') {χ χ1 χ2 : ℝ → ℝ} (d1 : ∀ x, HasDerivAt χ (χ1 x) x)
    (d2 : ∀ x, HasDerivAt χ1 (χ2 x) x) (c2 : Continuous χ2) (m1 : Memℒp χ 2 (volume : Measure ℝ))
    (m2 : Memℒp (fun x => -χ2 x + q x * χ x) 2 (volume : Measure ℝ)) (x : ℝ) :
    ∫ y, green u u' x y * (-χ2 y + q y * χ y) = χ x := by
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have cg : Continuous fun x => -χ2 x + q x * χ x := c2.neg.add (hq.cont.mul cχ)
  obtain ⟨F', hF⟩ := gT_regular hq h cg m2
  have mF : Memℒp (fun x => ∫ y, green u u' x y * (-χ2 y + q y * χ y)) 2 (volume : Measure ℝ) := by
    refine (memℒp_congr_ae ?_).1 (Lp.memℒp (gT hq h (m2.toLp _)))
    filter_upwards [gT_apply hq h (m2.toLp _)] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [m2.coeFn_toLp] with y hy
    rw [hy]
  have z := l2_zero hq (v := fun x => (∫ y, green u u' x y * (-χ2 y + q y * χ y)) - χ x) (w := fun x => F' x - χ1 x)
    (fun x => ⟨(hF x).1.sub (d1 x), ((hF x).2.sub (d2 x)).congr_deriv (by ring)⟩) (mF.sub m1).integrable_sq x
  exact sub_eq_zero.1 z

/-- 対称性（定理・重）：∫(−χ″ + qχ)φ = c∫χφ。仮定：χ は C² 級で χ、−χ″ + qχ ∈ L²、φ ∈ L² は φ″ = (q − c)φ の解 -/
theorem domain_symm (hq : Conf q) {χ χ1 χ2 : ℝ → ℝ} (d1 : ∀ x, HasDerivAt χ (χ1 x) x)
    (d2 : ∀ x, HasDerivAt χ1 (χ2 x) x) (c2 : Continuous χ2) (m1 : Memℒp χ 2 (volume : Measure ℝ))
    (m2 : Memℒp (fun x => -χ2 x + q x * χ x) 2 (volume : Measure ℝ)) {c : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : IsSol (fun x => q x - c) φ φ') (mφ : Memℒp φ 2 (volume : Measure ℝ)) :
    ∫ x, (-χ2 x + q x * χ x) * φ x = c * ∫ x, χ x * φ x := by
  obtain ⟨u, u', h⟩ := exists_dec hq.cont hq.even hq.one_le
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).1.continuousAt
  have eφ : (fun x => -((q x - c) * φ x) + q x * φ x) = fun x => c * φ x := funext fun x => by ring
  have m3 : Memℒp (fun x => -((q x - c) * φ x) + q x * φ x) 2 (volume : Measure ℝ) := by
    rw [eφ]
    exact mφ.const_mul c
  have k1 := domain_inverse hq h d1 d2 c2 m1 m2
  have k2 := domain_inverse hq h (fun x => (hφ x).1) (fun x => (hφ x).2) ((hq.cont.sub continuous_const).mul cφ) mφ m3
  have t1 : gT hq h (m2.toLp _) = m1.toLp χ := Lp.ext (by
    filter_upwards [gT_apply hq h (m2.toLp _), m1.coeFn_toLp] with x x1 x2
    rw [x1, x2, ← k1 x]
    refine integral_congr_ae ?_
    filter_upwards [m2.coeFn_toLp] with y hy
    rw [hy])
  have t2 : gT hq h (m3.toLp _) = mφ.toLp φ := Lp.ext (by
    filter_upwards [gT_apply hq h (m3.toLp _), mφ.coeFn_toLp] with x x1 x2
    rw [x1, x2, ← k2 x]
    refine integral_congr_ae ?_
    filter_upwards [m3.coeFn_toLp] with y hy
    rw [hy])
  have ip : ∀ {a b : ℝ → ℝ} (ha : Memℒp a 2 (volume : Measure ℝ)) (hb : Memℒp b 2 (volume : Measure ℝ)),
      (inner (ha.toLp a) (hb.toLp b) : ℝ) = ∫ x, a x * b x := fun ha hb => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x x1 x2
    rw [rin, x1, x2]
  have s : (inner (gT hq h (m2.toLp _)) (m3.toLp _) : ℝ) = inner (m2.toLp _) (gT hq h (m3.toLp _)) :=
    gT_symm hq h (m2.toLp _) (m3.toLp _)
  rw [t1, t2, ip, ip] at s
  rw [← s, ← integral_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show χ x * (-((q x - c) * φ x) + q x * φ x) = c * (χ x * φ x)
  ring

end CFT.LinearOde
