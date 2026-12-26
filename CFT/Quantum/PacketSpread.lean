/-
  はじめの波束のエネルギーの広がり（VI.8-B の道具）。

  c_i = ⟨χ_i, u₀⟩ として、Σ_{i∈s}(E_i − R²)²|c_i|² ≤ ‖(h_f − R²)u₀‖² ≤ K(B)ε（`spread`）。
  Σ_{i∈s}|c_i|² = 1 − ‖v‖² なので、s を大きくすると 1 に近づく（`mass`）。
-/
import CFT.Quantum.InitialPacket

namespace CFT.ModEnergy

open MeasureTheory Filter Topology CFT.LinearOde

variable {ε B C : ℝ} {ι : Type} {g g1 g2 : ℝ → ℝ}

/-- 補題（中）：⟨χ_i, h_fg⟩ = E_i⟨χ_i, g⟩ -/
theorem Eig.co_hh (S : Eig ε ι) (hε : ε ≠ 0) (h : Nice C g g1 g2) (i : ι) : S.co (hh ε g g2) i = S.E i * S.co g i := by
  have dχ : De 1 (S.χ i) := De.of (S.D0 i) (S.b0 i)
  have dχ1 : De 1 (S.χ1 i) := De.of (S.D0 i) (S.b1 i)
  have i1 : Integrable fun f => S.χ i f * hh ε g g2 f := (dχ.mul11 (hh_de ε h)).int ((S.cont i).mul (hh_cont ε h))
  have i2 : Integrable fun f => S.E i * (S.χ i f * g f) := ((dχ.mul11 (De.of h.C0 h.b0)).int ((S.cont i).mul h.cont.1)).const_mul _
  have hd : ∀ f, HasDerivAt (fun f => ε ^ 2 * (S.χ1 i f * g f - S.χ i f * g1 f)) (S.χ i f * hh ε g g2 f - S.E i * (S.χ i f * g f)) f := fun f => by
    refine ((((S.d1 i f).mul (h.d0 f)).sub ((S.d0 i f).mul (h.d1 f))).const_mul (ε ^ 2)).congr_deriv ?_
    unfold hh
    field_simp
    ring
  have lim := De.lim (Dm.wk (Dm.num (ε ^ 2)) ((dχ1.mul11 (De.of h.C0 h.b0)).sub (dχ.mul11 (De.of h.C0 h.b1))) : De 2 fun f => ε ^ 2 * (S.χ1 i f * g f - S.χ i f * g1 f))
  have ft := integral_of_hasDerivAt_of_tendsto hd (i1.sub i2) lim.2 lim.1
  rw [integral_sub i1 i2, integral_mul_left] at ft
  unfold Eig.co
  linarith

/-- 補題（中）：Bessel の不等式（積分の形） -/
theorem Eig.bessel (S : Eig ε ι) (hg : Memℒp g 2 (volume : Measure ℝ)) (s : Finset ι) : ∑ i ∈ s, S.co g i ^ 2 ≤ ∫ f, g f ^ 2 := by
  have h := S.orth.sum_inner_products_le (hg.toLp g) (s := s)
  have e : ‖hg.toLp g‖ ^ 2 = ∫ f, g f ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with f hf
    rw [rin, hf, sq]
  rw [← e]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [S.co_eq hg, Real.norm_eq_abs, _root_.sq_abs]

/-- 補題（中）：⟨χ_i, (h_f − k)g⟩² の和 -/
theorem Eig.spread1 (S : Eig ε ι) (hε : ε ≠ 0) (h : Nice C g g1 g2) (k : ℝ) (s : Finset ι) :
    ∑ i ∈ s, (S.E i - k) ^ 2 * S.co g i ^ 2 ≤ ∫ f, (hh ε g g2 f - k * g f) ^ 2 := by
  have d : De 1 fun f => hh ε g g2 f - k * g f := (hh_de ε h).sub (Dm.wk (Dm.num k) (De.of h.C0 h.b0))
  have ct : Continuous fun f => hh ε g g2 f - k * g f := (hh_cont ε h).sub (continuous_const.mul h.cont.1)
  have m : Memℒp (fun f => hh ε g g2 f - k * g f) 2 (volume : Measure ℝ) := (memℒp_two_iff_integrable_sq ct.aestronglyMeasurable).2
    (((d.mul11 d).int (ct.mul ct)).congr (Eventually.of_forall fun f => (sq _).symm))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (S.bessel m s)
  have dχ : De 1 (S.χ i) := De.of (S.D0 i) (S.b0 i)
  have i1 : Integrable fun f => S.χ i f * hh ε g g2 f := (dχ.mul11 (hh_de ε h)).int ((S.cont i).mul (hh_cont ε h))
  have i2 : Integrable fun f => k * (S.χ i f * g f) := ((dχ.mul11 (De.of h.C0 h.b0)).int ((S.cont i).mul h.cont.1)).const_mul _
  have e : S.co (fun f => hh ε g g2 f - k * g f) i = (S.E i - k) * S.co g i := by
    have e1 : S.co (fun f => hh ε g g2 f - k * g f) i = S.co (hh ε g g2) i - k * S.co g i := by
      unfold Eig.co
      rw [← integral_mul_left, ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun f => by ring)
    rw [e1, S.co_hh hε h]
    ring
  rw [e, mul_pow]

/-- 定理（中・主）：Σ(E_i − R²)²|c_i|² ≤ K(B)ε、R² = P² + V(c) -/
theorem spread (S : Eig ε ι) (hε : 0 < ε) (h1 : ε ≤ 1) {c P : ℝ} (hc : |c| ≤ B) (hP : |P| ≤ B) (s : Finset ι) :
    ∑ i ∈ s, (S.E i - (P ^ 2 + V c)) ^ 2 * (S.co (ga ε c P) i ^ 2 + S.co (gb ε c P) i ^ 2) ≤ KH B * ε := by
  obtain ⟨Ca, na⟩ := ga_nice c P hε
  obtain ⟨Cb, nb⟩ := gb_nice c P hε
  have i : ∀ {C : ℝ} {g g1 g2 : ℝ → ℝ}, Nice C g g1 g2 → Integrable fun f => (hh ε g g2 f - (P ^ 2 + V c) * g f) ^ 2 := fun {C g g1 g2} h => by
    have d : De 1 fun f => hh ε g g2 f - (P ^ 2 + V c) * g f := (hh_de ε h).sub (Dm.wk (Dm.num _) (De.of h.C0 h.b0))
    have ct : Continuous fun f => hh ε g g2 f - (P ^ 2 + V c) * g f := (hh_cont ε h).sub (continuous_const.mul h.cont.1)
    exact ((d.mul11 d).int (ct.mul ct)).congr (Eventually.of_forall fun f => (sq _).symm)
  have k := add_le_add (S.spread1 hε.ne' na (P ^ 2 + V c) s) (S.spread1 hε.ne' nb (P ^ 2 + V c) s)
  rw [← integral_add (i na) (i nb), ← Finset.sum_add_distrib] at k
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring)) (k.trans (packet_var c P hε h1 hc hP).2)

/-- 補題（中）：‖v‖² = ‖g‖² − Σc_i² -/
theorem Eig.v_sq (S : Eig ε ι) (h : Nice C g g1 g2) (s : Finset ι) : ∫ f, S.v g s f ^ 2 = (∫ f, g f ^ 2) - ∑ i ∈ s, S.co g i ^ 2 := by
  have dg := De.of h.C0 h.b0
  obtain ⟨dv, -⟩ := S.v_de h s
  obtain ⟨cv, -⟩ := S.v_cont h s
  have dχ : ∀ i, De 1 (S.χ i) := fun i => De.of (S.D0 i) (S.b0 i)
  have i0 : Integrable fun f => g f ^ 2 := ((dg.mul11 dg).int (h.cont.1.mul h.cont.1)).congr (Eventually.of_forall fun f => (sq _).symm)
  have i1 : ∀ i ∈ s, Integrable fun f => S.co g i * (S.χ i f * g f) := fun i _ => (((dχ i).mul11 dg).int ((S.cont i).mul h.cont.1)).const_mul _
  have i2 : ∀ i ∈ s, Integrable fun f => S.co g i * (S.χ i f * (g f - S.ps (S.co g) s f)) := fun i _ => (((dχ i).mul11 dv).int ((S.cont i).mul cv)).const_mul _
  have e : ∀ f, S.v g s f ^ 2 = g f ^ 2 - (∑ i ∈ s, S.co g i * (S.χ i f * g f)) - ∑ i ∈ s, S.co g i * (S.χ i f * (g f - S.ps (S.co g) s f)) := fun f => by
    have k1 : ∑ i ∈ s, S.co g i * (S.χ i f * g f) = S.ps (S.co g) s f * g f := by
      unfold Eig.ps; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have k2 : ∑ i ∈ s, S.co g i * (S.χ i f * (g f - S.ps (S.co g) s f)) = S.ps (S.co g) s f * (g f - S.ps (S.co g) s f) := by
      generalize g f - S.ps (S.co g) s f = z
      unfold Eig.ps; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [k1, k2]
    unfold Eig.v
    ring
  have j1 : Integrable fun f => g f ^ 2 - ∑ i ∈ s, S.co g i * (S.χ i f * g f) := i0.sub (integrable_finset_sum s i1)
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub j1 (integrable_finset_sum s i2), integral_sub i0 (integrable_finset_sum s i1),
    integral_finset_sum s i1, integral_finset_sum s i2]
  have z : ∑ i ∈ s, ∫ f, S.co g i * (S.χ i f * (g f - S.ps (S.co g) s f)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [integral_mul_left, S.res_orth h s hi, mul_zero]
  have w : ∑ i ∈ s, ∫ f, S.co g i * (S.χ i f * g f) = ∑ i ∈ s, S.co g i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [integral_mul_left, sq]; rfl
  rw [z, w, sub_zero]

/-- 定理（中・主）：Σ|c_i|² は 1 に近づく -/
theorem mass (S : Eig ε ι) (hε : 0 < ε) (c P : ℝ) :
    Tendsto (fun s : Finset ι => ∑ i ∈ s, (S.co (ga ε c P) i ^ 2 + S.co (gb ε c P) i ^ 2)) atTop (𝓝 1) := by
  obtain ⟨Ca, na⟩ := ga_nice c P hε
  obtain ⟨Cb, nb⟩ := gb_nice c P hε
  have t := ((S.tail na.mem).add (S.tail nb.mem)).const_sub 1
  rw [add_zero, sub_zero] at t
  have i0 : ∀ {C : ℝ} {g g1 g2 : ℝ → ℝ}, Nice C g g1 g2 → Integrable fun f => g f ^ 2 := fun {C g g1 g2} h =>
    (memℒp_two_iff_integrable_sq h.cont.1.aestronglyMeasurable).1 h.mem
  have n := gR_one c P hε
  unfold gR at n
  rw [integral_add (i0 na) (i0 nb)] at n
  refine t.congr fun s => ?_
  have e1 := S.v_sq na s
  have e2 := S.v_sq nb s
  rw [Finset.sum_add_distrib]
  change 1 - ((∫ f, S.v (ga ε c P) s f ^ 2) + ∫ f, S.v (gb ε c P) s f ^ 2) = _
  linarith

end CFT.ModEnergy
