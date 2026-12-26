/-
  Gauss 型の波束は、位相空間の一点に集まった波束（`Loc`）である（VI.8-B の道具）。

  gw(f) = ga + i·gb = (πε)^{−1/4}exp(−y²/2ε + iPy/ε)、y = f − c。εgw′ − iPgw = −y·gw。
-/
import CFT.Quantum.PacketOperator
import CFT.Quantum.GaussMoments

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy

variable {ε : ℝ} (c P : ℝ)

/-- 実部と虚部から作る波（定義） -/
noncomputable def cx (a b : ℝ → ℝ) (x : ℝ) : ℂ := a x + b x * I

theorem cx_sq (a b : ℝ → ℝ) (x : ℝ) : ‖cx a b x‖ ^ 2 = a x ^ 2 + b x ^ 2 := by
  unfold cx
  rw [Complex.norm_eq_abs, Complex.sq_abs, normSq_add_mul_I]

theorem cx_le {a b : ℝ → ℝ} {x K : ℝ} (h1 : |a x| ≤ K) (h2 : |b x| ≤ K) : ‖cx a b x‖ ≤ 2 * K := by
  unfold cx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem cx_deriv {a b : ℝ → ℝ} {a1 b1 x : ℝ} (h1 : HasDerivAt a a1 x) (h2 : HasDerivAt b b1 x) : HasDerivAt (cx a b) (a1 + b1 * I) x :=
  h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)

/-- 余りの 2 乗を実部と虚部で書く -/
theorem cx_D (a b a1 b1 : ℝ → ℝ) (x : ℝ) : ‖ε * cx a1 b1 x - I * P * cx a b x‖ ^ 2 = (ε * b1 x - P * a x) ^ 2 + (ε * a1 x + P * b x) ^ 2 := by
  have e : ε * cx a1 b1 x - I * P * cx a b x = ((ε * a1 x + P * b x : ℝ) : ℂ) + ((ε * b1 x - P * a x : ℝ) : ℂ) * I := by
    unfold cx
    push_cast
    linear_combination (-(P : ℂ) * b x) * I_sq
  rw [e, Complex.norm_eq_abs, Complex.sq_abs, normSq_add_mul_I]
  ring

/-- Gauss 型の波束（定義） -/
noncomputable def gw (ε c P : ℝ) : ℝ → ℂ := cx (ga ε c P) (gb ε c P)

theorem gw_sq (f : ℝ) : ‖gw ε c P f‖ ^ 2 = gR ε c P f := cx_sq _ _ _

/-- 補題（中）：中心と運動量によらない評価 -/
theorem gw_le (hε : 0 < ε) {R : ℝ} (hc : |c| ≤ R) (f : ℝ) : ‖gw ε c P f‖ ≤ 2 * (gN ε * Real.exp (2 * ε + 2 * R)) * Real.exp (-|f|) := by
  have hn := (gN_pos hε).le
  have hE : 0 ≤ gE ε (f - c) := (Real.exp_pos _).le
  have k := gE_le c hε f
  have e1 : Real.exp (-|f|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg f])
  have e0 := Real.exp_pos (-|f|)
  have k2 : gE ε (f - c) ≤ Real.exp (2 * ε + 2 * R) * Real.exp (-|f|) := by
    refine k.trans (mul_le_mul (Real.exp_le_exp.2 (by linarith)) ?_ (by positivity) (Real.exp_pos _).le)
    nlinarith
  have t : ∀ t : ℝ, |t| ≤ 1 → |gN ε * (gE ε (f - c) * t)| ≤ gN ε * (Real.exp (2 * ε + 2 * R) * Real.exp (-|f|)) := fun t ht => by
    rw [abs_mul, abs_mul, _root_.abs_of_nonneg hn, _root_.abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hE ht).trans k2) hn
  have := cx_le (a := ga ε c P) (b := gb ε c P) (x := f) (t _ (Real.abs_cos_le_one _)) (t _ (Real.abs_sin_le_one _))
  unfold gw
  linarith

/-- 定理（中・主）：Gauss 型の波束は (c, P) に集まっている -/
theorem gw_loc (hε : 0 < ε) : ∃ C, Loc C ε 4 c P (gw ε c P) (cx (ga1 ε c P) (gb1 ε c P)) := by
  obtain ⟨Ca, na⟩ := ga_nice c P hε
  obtain ⟨Cb, nb⟩ := gb_nice c P hε
  have e0 : ∀ x, 0 ≤ Real.exp (-|x|) := fun x => (Real.exp_pos _).le
  have m := (mom c P hε 1).2
  norm_num at m
  have l1 : ∀ x, Ca * Real.exp (-|x|) ≤ (Ca + Cb) * Real.exp (-|x|) := fun x => mul_le_mul_of_nonneg_right (by linarith [nb.C0]) (e0 x)
  have l2 : ∀ x, Cb * Real.exp (-|x|) ≤ (Ca + Cb) * Real.exp (-|x|) := fun x => mul_le_mul_of_nonneg_right (by linarith [na.C0]) (e0 x)
  refine ⟨2 * (Ca + Cb), ⟨by linarith [na.C0, nb.C0], fun x => cx_deriv (na.d0 x) (nb.d0 x), ?_, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := g1_cont (ε := ε) c P
    unfold cx
    fun_prop
  · have := cx_le ((na.b0 x).trans (l1 x)) ((nb.b0 x).trans (l2 x))
    unfold gw
    linarith
  · have := cx_le ((na.b1 x).trans (l1 x)) ((nb.b1 x).trans (l2 x))
    linarith
  · simp only [gw_sq]
    exact (gR_one c P hε).le
  · simp only [gw_sq]
    linarith
  · have e : ∀ x, ‖ε * cx (ga1 ε c P) (gb1 ε c P) x - I * P * gw ε c P x‖ ^ 2 = (x - c) ^ 2 * gR ε c P x := fun x => by
      unfold gw
      rw [cx_D]
      have e1 : ε * gb1 ε c P x - P * ga ε c P x = -((x - c) * gb ε c P x) := by unfold gb1; field_simp
      have e2 : ε * ga1 ε c P x + P * gb ε c P x = -((x - c) * ga ε c P x) := by unfold ga1; field_simp
      rw [e1, e2]
      unfold gR
      ring
    simp only [e]
    linarith

end CFT.WavePacket
