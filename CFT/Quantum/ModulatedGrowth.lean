/-
  変調エネルギーの成長の評価（VI.8-B の道具）。

  G(η) = ∫ g(η, f)df。波が一様に Ce^{−|f|} 以下で小さく、|P|、|c| ≤ B なら
  G(η) ≤ G(0)e^{(4B + 3)|η|}（`growth_G`）。G(0) = O(ε) なら、波束は幅 √ε のまま古典の軌道に沿う。
-/
import CFT.Quantum.ModulatedBounds

namespace CFT.ModEnergy

open MeasureTheory Set Filter Topology

variable {ε C B : ℝ} {a b a1 b1 m n m1 n1 : ℝ → ℝ → ℝ} {c P : ℝ → ℝ}

/-- G(η) = ∫ g df（定義） -/
noncomputable def Gm (ε : ℝ) (c P : ℝ → ℝ) (a b a1 b1 : ℝ → ℝ → ℝ) (η : ℝ) : ℝ := ∫ f, dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f

theorem Wave.cont (h : Wave ε a b a1 b1 m n m1 n1) (η : ℝ) : Continuous (a η) ∧ Continuous (b η) ∧ Continuous (a1 η) ∧ Continuous (b1 η) ∧
    Continuous (m η) ∧ Continuous (n η) :=
  ⟨continuous_iff_continuousAt.2 fun f => (h.fa η f).continuousAt, continuous_iff_continuousAt.2 fun f => (h.fb η f).continuousAt,
    continuous_iff_continuousAt.2 fun f => (h.fa1 η f).continuousAt, continuous_iff_continuousAt.2 fun f => (h.fb1 η f).continuousAt,
    continuous_iff_continuousAt.2 fun f => (h.fm η f).continuousAt, continuous_iff_continuousAt.2 fun f => (h.fn η f).continuousAt⟩

theorem dens_cont (h : Wave ε a b a1 b1 m n m1 n1) (c P η : ℝ) : Continuous fun f => dens ε c P (a η f) (b η f) (a1 η f) (b1 η f) f := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h.cont η
  unfold dens W
  fun_prop

theorem rest_cont (h : Wave ε a b a1 b1 m n m1 n1) (c P η : ℝ) : Continuous fun f => rest ε c P (a η f) (b η f) (a1 η f) (b1 η f) f := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h.cont η
  unfold rest V1
  fun_prop

theorem dens_nonneg (ε c P a b a1 b1 f : ℝ) : 0 ≤ dens ε c P a b a1 b1 f := by
  rw [dens_sq]
  have : 0 ≤ W c f := (sq_nonneg _).trans (W_ge c f)
  positivity

theorem int_of_bound {F : ℝ → ℝ} (hF : AEStronglyMeasurable F volume) {K : ℝ} (h : ∀ f, |F f| ≤ K * Real.exp (-|f|)) : Integrable F :=
  Integrable.mono' (exp_abs_int.const_mul K) hF (Eventually.of_forall h)

/-- 定理（中）：G′ = ∫rest -/
theorem Gm_deriv (hε : ε ≠ 0) (h : Wave ε a b a1 b1 m n m1 n1) (hs : Small C a b a1 b1 m n m1 n1) (hc : ∀ η, HasDerivAt c (-P η) η)
    (hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η) (bc : ∀ η, |c η| ≤ B) (bP : ∀ η, |P η| ≤ B) (η : ℝ) :
    HasDerivAt (Gm ε c P a b a1 b1) (∫ f, rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f) η := by
  obtain ⟨K1, k1, b1'⟩ := (dm_dens (ε := ε) hs bc bP).two
  obtain ⟨K2, k2, b2⟩ := (dm_Jf (ε := ε) hs bc bP).two
  obtain ⟨K3, k3, b3⟩ := (dm_flux (ε := ε) hs bc bP).two
  have br : ∀ η f, |rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f| ≤ (4 * B + 3) * K1 * Real.exp (-|f|) := fun η f => by
    refine (rest_le _ _ _ _ _ _ _ _).trans ?_
    have h1 := (le_abs_self _).trans (b1' η (mem_univ _) f)
    have h0 := dens_nonneg ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f
    calc _ ≤ (4 * B + 3) * dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f := mul_le_mul_of_nonneg_right (by linarith [bP η]) h0
      _ ≤ (4 * B + 3) * (K1 * Real.exp (-|f|)) := mul_le_mul_of_nonneg_left h1 (by linarith [(abs_nonneg _).trans (bP η)])
      _ = _ := by ring
  have cd := fun η => dens_cont h (c η) (P η) η
  have cr := rest_cont h (c η) (P η) η
  have mJ : AEStronglyMeasurable (fun f => Jf ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) (m1 η f) (n1 η f) f) volume := by
    have e : (fun f => Jf ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) (m1 η f) (n1 η f) f)
        = deriv fun f => flux ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f :=
      funext fun f => (flux_deriv hε h (c η) (P η) η f).deriv.symm
    rw [e]
    exact (measurable_deriv _).aestronglyMeasurable
  have iJ := int_of_bound mJ (b2 η (mem_univ _))
  have ir := int_of_bound cr.aestronglyMeasurable (br η)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun η f => dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f)
    (F' := fun η f => Jf ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) (m1 η f) (n1 η f) f
      + rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f)
    (bound := fun f => (K2 + (4 * B + 3) * K1) * Real.exp (-|f|)) (x₀ := η) one_pos
    (Eventually.of_forall fun η => (cd η).aestronglyMeasurable) (int_of_bound (cd η).aestronglyMeasurable (b1' η (mem_univ _)))
    (mJ.add cr.aestronglyMeasurable) (Eventually.of_forall fun f η _ => ?_) (exp_abs_int.const_mul _)
    (Eventually.of_forall fun f η _ => dens_deriv' hε h hc hP η f)).2
  · refine key.congr_deriv ?_
    rw [integral_add iJ ir]
    have z1 : Tendsto (fun f => flux ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f) atTop (𝓝 0) :=
      squeeze_zero_norm (b3 η (mem_univ _)) (by simpa using exp_abs_top.const_mul K3)
    have z2 : Tendsto (fun f => flux ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f) atBot (𝓝 0) :=
      squeeze_zero_norm (b3 η (mem_univ _)) (by simpa using exp_abs_bot.const_mul K3)
    rw [integral_of_hasDerivAt_of_tendsto (fun f => flux_deriv hε h (c η) (P η) η f) iJ z2 z1, sub_self, zero_add]
  · rw [Real.norm_eq_abs]
    exact ((abs_add _ _).trans (add_le_add (b2 η (mem_univ _) f) (br η f))).trans (le_of_eq (by ring))

/-- 定理（重・主）：G(η) ≤ G(0)e^{(4B + 3)|η|} -/
theorem growth_G (hε : ε ≠ 0) (h : Wave ε a b a1 b1 m n m1 n1) (hs : Small C a b a1 b1 m n m1 n1) (hc : ∀ η, HasDerivAt c (-P η) η)
    (hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η) (bc : ∀ η, |c η| ≤ B) (bP : ∀ η, |P η| ≤ B) (η : ℝ) :
    Gm ε c P a b a1 b1 η ≤ Gm ε c P a b a1 b1 0 * Real.exp ((4 * B + 3) * |η|) := by
  set K := 4 * B + 3
  have hd := fun η => Gm_deriv hε h hs hc hP bc bP η
  obtain ⟨K1, -, b1'⟩ := (dm_dens (ε := ε) hs bc bP).two
  have hr : ∀ η, |∫ f, rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f| ≤ K * Gm ε c P a b a1 b1 η := fun η => by
    have id := int_of_bound (dens_cont h (c η) (P η) η).aestronglyMeasurable (b1' η (mem_univ _))
    unfold Gm
    rw [← integral_mul_left, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (id.const_mul K) (Eventually.of_forall fun f => ?_)
    rw [Real.norm_eq_abs]
    refine (rest_le _ _ _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (dens_nonneg _ _ _ _ _ _ _ _))
    simp only [K]
    linarith [bP η]
  have hG : ∀ s : ℝ, ∀ η, HasDerivAt (fun η => Gm ε c P a b a1 b1 η * Real.exp (s * η))
      ((∫ f, rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f) * Real.exp (s * η) + Gm ε c P a b a1 b1 η * (Real.exp (s * η) * (s * 1))) η :=
    fun s η => (hd η).mul (((hasDerivAt_id η).const_mul s).exp)
  rcases le_total 0 η with h0 | h0
  · have anti : Antitone fun η => Gm ε c P a b a1 b1 η * Real.exp (-K * η) := by
      refine antitone_of_deriv_nonpos (fun η => (hG (-K) η).differentiableAt) fun η => ?_
      rw [(hG (-K) η).deriv]
      have := (abs_le.mp (hr η)).2
      nlinarith [mul_le_mul_of_nonneg_right this (Real.exp_pos (-K * η)).le]
    have h1 := anti h0
    simp only [mul_zero, Real.exp_zero, mul_one] at h1
    rw [abs_of_nonneg h0]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * η)).le
    rw [mul_assoc, ← Real.exp_add, show -K * η + K * η = 0 by ring, Real.exp_zero, mul_one] at h2
    exact h2
  · have mono : Monotone fun η => Gm ε c P a b a1 b1 η * Real.exp (K * η) := by
      refine monotone_of_deriv_nonneg (fun η => (hG K η).differentiableAt) fun η => ?_
      rw [(hG K η).deriv]
      have := (abs_le.mp (hr η)).1
      nlinarith [mul_le_mul_of_nonneg_right this (Real.exp_pos (K * η)).le]
    have h1 := mono h0
    simp only [mul_zero, Real.exp_zero, mul_one] at h1
    rw [abs_of_nonpos h0]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * -η)).le
    rw [mul_assoc, ← Real.exp_add, show K * η + K * -η = 0 by ring, Real.exp_zero, mul_one] at h2
    exact h2

end CFT.ModEnergy
