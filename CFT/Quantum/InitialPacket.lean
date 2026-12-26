/-
  はじめの波束を固有関数の有限和で切ったものの変調エネルギー（VI.8-B の道具）。

  u₀ = ga + i·gb、u_s = Σ_{i∈s}⟨χ_i, u₀⟩χ_i、v = u₀ − u_s。g(u_s) ≤ 2g(u₀) + 2g(v)、g(v) ≤ 5(ε²|v′|² + V|v|²) + K|v|² で、
  右の 2 つめは s を大きくすると 0 に近づく。だから ∫g(u_s) ≤ 80(1 + B²)ε + δ（`initial_dens`）。
-/
import CFT.Quantum.PacketEnergy

namespace CFT.ModEnergy

open MeasureTheory Filter Topology

variable {ε B : ℝ} {ι : Type}

/-- 定数（定義） -/
def KW (B : ℝ) : ℝ := (4 * B ^ 3 + 4 * B) ^ 2 + 11 + 9 * B ^ 2

/-- 補題（中）：W ≤ 5V + 定数 -/
theorem W_le {c : ℝ} (hc : |c| ≤ B) (f : ℝ) : W c f + 2 * B ^ 2 ≤ 5 * V f + KW B := by
  have hB : c ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
  have ka : V1 c ^ 2 ≤ (4 * B ^ 3 + 4 * B) ^ 2 := by
    have h3 : |c ^ 3| ≤ B ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 3
    have := abs_le.1 h3
    have := abs_le.1 hc
    unfold V1
    refine sq_le_sq' ?_ ?_ <;> linarith
  have h1 : f ^ 2 ≤ 3 / 2 + V f / 2 := by unfold V; nlinarith [sq_nonneg (f ^ 2 - 2)]
  have h2 : (f - c) ^ 2 ≤ 2 * f ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (f + c)]
  have h3 : -(V1 c * (f - c)) ≤ V1 c ^ 2 / 2 + (f - c) ^ 2 / 2 := by nlinarith [sq_nonneg (V1 c + (f - c))]
  have h4 := V_nonneg c
  have h5 := V_nonneg f
  rw [W_eq]
  unfold KW
  nlinarith [sq_nonneg (4 * B ^ 3 + 4 * B)]

/-- 補題（中）：g(v) ≤ 5(ε²|v′|² + V|v|²) + K|v|² -/
theorem dens_le {c P : ℝ} (hc : |c| ≤ B) (hP : |P| ≤ B) (a b a1 b1 f : ℝ) :
    dens ε c P a b a1 b1 f ≤ 5 * ((ε ^ 2 * a1 ^ 2 + V f * a ^ 2) + (ε ^ 2 * b1 ^ 2 + V f * b ^ 2)) + KW B * (a ^ 2 + b ^ 2) := by
  have hP2 : P ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hP).1 (abs_le.1 hP).2
  have h1 := mul_le_mul_of_nonneg_right (W_le hc f) (by positivity : 0 ≤ a ^ 2 + b ^ 2)
  have h2 := mul_le_mul_of_nonneg_right hP2 (by positivity : 0 ≤ a ^ 2 + b ^ 2)
  have h3 : 0 ≤ ε ^ 2 * (a1 ^ 2 + b1 ^ 2) := by positivity
  rw [dens_sq]
  nlinarith [sq_nonneg (ε * b1 + P * a), sq_nonneg (ε * a1 - P * b)]

/-- 補題（中）：g(u − v) ≤ 2g(u) + 2g(v) -/
theorem dens_sub (ε c P a b a1 b1 a' b' a1' b1' f : ℝ) :
    dens ε c P (a - a') (b - b') (a1 - a1') (b1 - b1') f ≤ 2 * dens ε c P a b a1 b1 f + 2 * dens ε c P a' b' a1' b1' f := by
  have h := dens_nonneg ε c P (a + a') (b + b') (a1 + a1') (b1 + b1') f
  have e : dens ε c P (a - a') (b - b') (a1 - a1') (b1 - b1') f + dens ε c P (a + a') (b + b') (a1 + a1') (b1 + b1') f
      = 2 * dens ε c P a b a1 b1 f + 2 * dens ε c P a' b' a1' b1' f := by unfold dens; ring
  linarith

theorem Nice.mem {C : ℝ} {g g1 g2 : ℝ → ℝ} (h : Nice C g g1 g2) : Memℒp g 2 (volume : Measure ℝ) := by
  have dg := De.of h.C0 h.b0
  exact (memℒp_two_iff_integrable_sq h.cont.1.aestronglyMeasurable).2
    (((dg.mul11 dg).int (h.cont.1.mul h.cont.1)).congr (Eventually.of_forall fun f => (sq _).symm))

theorem Eig.v_int (S : Eig ε ι) {C : ℝ} {g g1 g2 : ℝ → ℝ} (h : Nice C g g1 g2) (s : Finset ι) :
    Integrable (fun f => S.v g s f ^ 2) ∧ Integrable fun f => ε ^ 2 * S.v1 g g1 s f ^ 2 + V f * S.v g s f ^ 2 := by
  obtain ⟨dv, dv1⟩ := S.v_de h s
  obtain ⟨cv, cv1⟩ := S.v_cont h s
  refine ⟨((dv.mul11 dv).int (cv.mul cv)).congr (Eventually.of_forall fun f => (sq _).symm), ?_⟩
  refine De.int ?_ ((continuous_const.mul (cv1.pow 2)).add (V_cont.mul (cv.pow 2)))
  exact ((Dm.wk (Dm.num (ε ^ 2)) (dv1.mul11 dv1)).add (Dm.wk Dm.V (dv.mul11 dv))).congr fun _ f => by ring

/-- 定理（重・主）：切った和の変調エネルギーは、s を大きくすれば 80(1 + B²)ε + δ 以下 -/
theorem initial_dens (S : Eig ε ι) (hε : 0 < ε) (h1 : ε ≤ 1) {c P : ℝ} (hc : |c| ≤ B) (hP : |P| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in (atTop : Filter (Finset ι)),
      ∫ f, dens ε c P (S.ps (S.co (ga ε c P)) s f) (S.ps (S.co (gb ε c P)) s f) (S.ps1 (S.co (ga ε c P)) s f) (S.ps1 (S.co (gb ε c P)) s f) f
        ≤ 80 * (1 + B ^ 2) * ε + δ := by
  obtain ⟨Ca, na⟩ := ga_nice c P hε
  obtain ⟨Cb, nb⟩ := gb_nice c P hε
  obtain ⟨iD, bD⟩ := packet_dens c P hε h1 hc
  have t := ((((S.energy_tail hε.ne' na).add (S.energy_tail hε.ne' nb)).const_mul 5).add
    (((S.tail na.mem).add (S.tail nb.mem)).const_mul (KW B))).const_mul 2
  simp only [add_zero, mul_zero] at t
  filter_upwards [t.eventually_lt_const hδ] with s hs
  obtain ⟨a0, a1⟩ := S.v_int na s
  obtain ⟨b0, b1⟩ := S.v_int nb s
  have iE : Integrable fun f => (ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2)
      + (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2) := a1.add b1
  have iN : Integrable fun f => S.v (ga ε c P) s f ^ 2 + S.v (gb ε c P) s f ^ 2 := a0.add b0
  have iR : Integrable fun f => 5 * ((ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2)
      + (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2)) + KW B * (S.v (ga ε c P) s f ^ 2 + S.v (gb ε c P) s f ^ 2) :=
    (iE.const_mul 5).add (iN.const_mul (KW B))
  have key : ∀ f, dens ε c P (S.ps (S.co (ga ε c P)) s f) (S.ps (S.co (gb ε c P)) s f) (S.ps1 (S.co (ga ε c P)) s f) (S.ps1 (S.co (gb ε c P)) s f) f
      ≤ 2 * gD ε c P f + 2 * (5 * ((ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2)
      + (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2)) + KW B * (S.v (ga ε c P) s f ^ 2 + S.v (gb ε c P) s f ^ 2)) := fun f => by
    have k1 := dens_sub ε c P (ga ε c P f) (gb ε c P f) (ga1 ε c P f) (gb1 ε c P f) (S.v (ga ε c P) s f) (S.v (gb ε c P) s f)
      (S.v1 (ga ε c P) (ga1 ε c P) s f) (S.v1 (gb ε c P) (gb1 ε c P) s f) f
    have k2 := dens_le (ε := ε) hc hP (S.v (ga ε c P) s f) (S.v (gb ε c P) s f) (S.v1 (ga ε c P) (ga1 ε c P) s f) (S.v1 (gb ε c P) (gb1 ε c P) s f) f
    have e : ∀ x y : ℝ, x - (x - y) = y := fun x y => by ring
    have e1 : ga ε c P f - S.v (ga ε c P) s f = S.ps (S.co (ga ε c P)) s f := e _ _
    have e2 : gb ε c P f - S.v (gb ε c P) s f = S.ps (S.co (gb ε c P)) s f := e _ _
    have e3 : ga1 ε c P f - S.v1 (ga ε c P) (ga1 ε c P) s f = S.ps1 (S.co (ga ε c P)) s f := e _ _
    have e4 : gb1 ε c P f - S.v1 (gb ε c P) (gb1 ε c P) s f = S.ps1 (S.co (gb ε c P)) s f := e _ _
    rw [e1, e2, e3, e4] at k1
    unfold gD
    linarith
  have iT : Integrable fun f => 2 * gD ε c P f + 2 * (5 * ((ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2)
      + (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2)) + KW B * (S.v (ga ε c P) s f ^ 2 + S.v (gb ε c P) s f ^ 2)) :=
    (iD.const_mul 2).add (iR.const_mul 2)
  have m := integral_mono_of_nonneg (Eventually.of_forall fun f => dens_nonneg _ _ _ _ _ _ _ _) iT (Eventually.of_forall key)
  refine m.trans ?_
  have q : ∫ f, (2 * gD ε c P f + 2 * (5 * ((ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2)
      + (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2)) + KW B * (S.v (ga ε c P) s f ^ 2 + S.v (gb ε c P) s f ^ 2)))
      = 2 * (∫ f, gD ε c P f) + 2 * (5 * ((∫ f, (ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2))
        + ∫ f, (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2)) + KW B * ((∫ f, S.v (ga ε c P) s f ^ 2) + ∫ f, S.v (gb ε c P) s f ^ 2)) := by
    rw [integral_add (iD.const_mul 2) (iR.const_mul 2), integral_mul_left, integral_mul_left, integral_add (iE.const_mul 5) (iN.const_mul (KW B)),
      integral_mul_left, integral_mul_left, integral_add a1 b1, integral_add a0 b0]
  refine (le_of_eq q).trans ?_
  have hs' : 2 * (5 * ((∫ f, (ε ^ 2 * S.v1 (ga ε c P) (ga1 ε c P) s f ^ 2 + V f * S.v (ga ε c P) s f ^ 2))
        + ∫ f, (ε ^ 2 * S.v1 (gb ε c P) (gb1 ε c P) s f ^ 2 + V f * S.v (gb ε c P) s f ^ 2)) + KW B * ((∫ f, S.v (ga ε c P) s f ^ 2) + ∫ f, S.v (gb ε c P) s f ^ 2)) < δ := hs
  linarith

end CFT.ModEnergy
