/-
  固有関数の展開の部分和は、エネルギーでも収束する（VI.8-B の道具）。

  v = g − Σ_{i∈s}c_iχ_i として Q(v) = ∫(ε²v′² + Vv²) = ∫v·h_fg（`energy_eq`）。だから Q(v)² ≤ ∫v²·∫(h_fg)² → 0（`energy_tail`）。
-/
import CFT.Quantum.EigenEnergy

namespace CFT.ModEnergy

open MeasureTheory Set Filter Topology CFT.LinearOde

variable {ε C : ℝ} {ι : Type} {g g1 g2 : ℝ → ℝ}

theorem Dm.wk {F : ℝ → ℝ → ℝ} {I : Set ℝ} (h : Dm I 0 F) {j : ℕ} {G : ℝ → ℝ → ℝ} (h' : Dm I j G) : Dm I j fun η f => F η f * G η f := h.cmul h'

/-- h_fg = Vg − ε²g″（定義） -/
noncomputable def hh (ε : ℝ) (g g2 : ℝ → ℝ) (f : ℝ) : ℝ := V f * g f - ε ^ 2 * g2 f

/-- 残り v とその微分（定義） -/
noncomputable def Eig.v (B : Eig ε ι) (g : ℝ → ℝ) (s : Finset ι) (f : ℝ) : ℝ := g f - B.ps (B.co g) s f
noncomputable def Eig.v1 (B : Eig ε ι) (g g1 : ℝ → ℝ) (s : Finset ι) (f : ℝ) : ℝ := g1 f - B.ps1 (B.co g) s f

theorem Nice.cont (h : Nice C g g1 g2) : Continuous g ∧ Continuous g1 :=
  ⟨continuous_iff_continuousAt.2 fun f => (h.d0 f).continuousAt, continuous_iff_continuousAt.2 fun f => (h.d1 f).continuousAt⟩

theorem Eig.v_de (B : Eig ε ι) (h : Nice C g g1 g2) (s : Finset ι) : De 1 (B.v g s) ∧ De 1 (B.v1 g g1 s) :=
  ⟨(De.of h.C0 h.b0).sub (B.ps_de _ s).1, (De.of h.C0 h.b1).sub (B.ps_de _ s).2⟩

theorem Eig.v_cont (B : Eig ε ι) (h : Nice C g g1 g2) (s : Finset ι) : Continuous (B.v g s) ∧ Continuous (B.v1 g g1 s) :=
  ⟨h.cont.1.sub (B.ps_cont _ s).1, h.cont.2.sub (B.ps_cont _ s).2⟩

theorem hh_de (ε : ℝ) (h : Nice C g g1 g2) : De 1 (hh ε g g2) :=
  (Dm.wk Dm.V (De.of h.C0 h.b0)).sub (Dm.wk (Dm.num (ε ^ 2)) (De.of h.C0 h.b2))

theorem hh_cont (ε : ℝ) (h : Nice C g g1 g2) : Continuous (hh ε g g2) := (V_cont.mul h.cont.1).sub (continuous_const.mul h.c2)

/-- 定理（中・主）：Q(v) = ∫v·h_fg -/
theorem Eig.energy_eq (B : Eig ε ι) (hε : ε ≠ 0) (h : Nice C g g1 g2) (s : Finset ι) :
    ∫ f, (ε ^ 2 * B.v1 g g1 s f ^ 2 + V f * B.v g s f ^ 2) = ∫ f, B.v g s f * hh ε g g2 f := by
  obtain ⟨dv, dv1⟩ := B.v_de h s
  obtain ⟨cv, cv1⟩ := B.v_cont h s
  have dE := (B.ps_de (fun i => B.E i * B.co g i) s).1
  have cE := (B.ps_cont (fun i => B.E i * B.co g i) s).1
  have i1 : Integrable fun f => ε ^ 2 * B.v1 g g1 s f ^ 2 + V f * B.v g s f ^ 2 := by
    refine De.int ?_ ((continuous_const.mul (cv1.pow 2)).add (V_cont.mul (cv.pow 2)))
    exact ((Dm.wk (Dm.num (ε ^ 2)) (dv1.mul11 dv1)).add (Dm.wk Dm.V (dv.mul11 dv))).congr fun _ f => by ring
  have i2 : Integrable fun f => B.v g s f * hh ε g g2 f := (dv.mul11 (hh_de ε h)).int (cv.mul (hh_cont ε h))
  have i3 : Integrable fun f => B.v g s f * B.ps (fun i => B.E i * B.co g i) s f := (dv.mul11 dE).int (cv.mul cE)
  have hd : ∀ f, HasDerivAt (fun f => ε ^ 2 * (B.v g s f * B.v1 g g1 s f))
      ((ε ^ 2 * B.v1 g g1 s f ^ 2 + V f * B.v g s f ^ 2) - B.v g s f * hh ε g g2 f + B.v g s f * B.ps (fun i => B.E i * B.co g i) s f) f := fun f => by
    have k1 : HasDerivAt (B.v g s) (B.v1 g g1 s f) f := (h.d0 f).sub (B.ps_deriv _ s f)
    have k2 : HasDerivAt (B.v1 g g1 s) _ f := (h.d1 f).sub (B.ps1_deriv _ s f)
    refine ((k1.mul k2).const_mul (ε ^ 2)).congr_deriv ?_
    unfold hh Eig.v Eig.v1
    field_simp
    ring
  have lim := De.lim ((Dm.wk (Dm.num (ε ^ 2)) (dv.mul11 dv1)) : De 2 fun f => ε ^ 2 * (B.v g s f * B.v1 g g1 s f))
  have ft := integral_of_hasDerivAt_of_tendsto hd ((i1.sub i2).add i3) lim.2 lim.1
  have z : ∫ f, B.v g s f * B.ps (fun i => B.E i * B.co g i) s f = 0 := by
    have e : ∀ f, B.v g s f * B.ps (fun i => B.E i * B.co g i) s f = ∑ i ∈ s, B.E i * B.co g i * (B.χ i f * (g f - B.ps (B.co g) s f)) := fun f => by
      unfold Eig.v Eig.ps
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have ii : ∀ i ∈ s, Integrable fun f => B.E i * B.co g i * (B.χ i f * (g f - B.ps (B.co g) s f)) := fun i _ =>
      (((De.of (B.D0 i) (B.b0 i)).mul11 dv).int ((B.cont i).mul cv)).const_mul _
    rw [integral_congr_ae (Eventually.of_forall e), integral_finset_sum _ ii]
    exact Finset.sum_eq_zero fun i hi => by rw [integral_mul_left, B.res_orth h s hi, mul_zero]
  have e1 : ∫ f, ((ε ^ 2 * B.v1 g g1 s f ^ 2 + V f * B.v g s f ^ 2) - B.v g s f * hh ε g g2 f + B.v g s f * B.ps (fun i => B.E i * B.co g i) s f)
      = (∫ f, (ε ^ 2 * B.v1 g g1 s f ^ 2 + V f * B.v g s f ^ 2)) - (∫ f, B.v g s f * hh ε g g2 f) + 0 := by
    have a1 := integral_add (i1.sub i2) i3
    simp only [Pi.sub_apply] at a1
    rw [a1, integral_sub i1 i2, z]
  rw [e1] at ft
  linarith

/-- 補題（軽）：Cauchy–Schwarz（積分の形） -/
theorem int_cs {F G : ℝ → ℝ} (h1 : Integrable fun f => F f ^ 2) (h2 : Integrable fun f => F f * G f) (h3 : Integrable fun f => G f ^ 2) :
    (∫ f, F f * G f) ^ 2 ≤ (∫ f, F f ^ 2) * ∫ f, G f ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ (∫ f, F f ^ 2) * (t * t) + 2 * (∫ f, F f * G f) * t + ∫ f, G f ^ 2 := fun t => by
    have e : ∫ f, (t * F f + G f) ^ 2 = (∫ f, F f ^ 2) * (t * t) + 2 * (∫ f, F f * G f) * t + ∫ f, G f ^ 2 := by
      have i1 := h1.const_mul (t * t)
      have i2 := h2.const_mul (2 * t)
      have e0 : ∀ f, (t * F f + G f) ^ 2 = t * t * F f ^ 2 + 2 * t * (F f * G f) + G f ^ 2 := fun f => by ring
      have a1 := integral_add (i1.add i2) h3
      simp only [Pi.add_apply] at a1
      rw [integral_congr_ae (Eventually.of_forall e0), a1, integral_add i1 i2, integral_mul_left, integral_mul_left]
      ring
    rw [← e]
    exact integral_nonneg fun f => sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  linarith

theorem V_nonneg (f : ℝ) : 0 ≤ V f := sq_nonneg _

/-- 定理（中・主）：エネルギーの尾は 0 に収束する -/
theorem Eig.energy_tail (B : Eig ε ι) (hε : ε ≠ 0) (h : Nice C g g1 g2) :
    Tendsto (fun s : Finset ι => ∫ f, (ε ^ 2 * B.v1 g g1 s f ^ 2 + V f * B.v g s f ^ 2)) atTop (𝓝 0) := by
  have dg := De.of h.C0 h.b0
  have i0 : Integrable fun f => g f ^ 2 := ((dg.mul11 dg).int (h.cont.1.mul h.cont.1)).congr (Eventually.of_forall fun f => (sq _).symm)
  have hg : Memℒp g 2 (volume : Measure ℝ) := (memℒp_two_iff_integrable_sq h.cont.1.aestronglyMeasurable).2 i0
  have t1 := (B.tail hg).mul_const (∫ f, hh ε g g2 f ^ 2)
  rw [zero_mul] at t1
  have t2 := t1.sqrt
  rw [Real.sqrt_zero] at t2
  refine squeeze_zero (fun s => integral_nonneg fun f => ?_) (fun s => ?_) t2
  · exact add_nonneg (by positivity) (mul_nonneg (V_nonneg f) (sq_nonneg _))
  · obtain ⟨dv, -⟩ := B.v_de h s
    obtain ⟨cv, -⟩ := B.v_cont h s
    have dh := hh_de ε h
    have ch := hh_cont ε h
    have k := int_cs (((dv.mul11 dv).int (cv.mul cv)).congr (Eventually.of_forall fun f => (sq _).symm)) ((dv.mul11 dh).int (cv.mul ch))
      (((dh.mul11 dh).int (ch.mul ch)).congr (Eventually.of_forall fun f => (sq _).symm))
    rw [B.energy_eq hε h]
    exact Real.le_sqrt_of_sq_le k

end CFT.ModEnergy
