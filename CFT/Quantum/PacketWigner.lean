/-
  二点関数の積分 W_ε(b) = ∬b(q, y)Ψ(q + εy/2)conjΨ(q − εy/2) は、作用素 T_b の期待値（VI.8-B の道具）。

  W_ε(b) = ∫conjΨ·T_bΨ（`wig_eq`）。Ψ は可測で A·e^{−|x|−|f|} 以下、b は y について `Box Y` の外で 0。
-/
import CFT.Quantum.PacketFamily
import CFT.Quantum.SemiclassicalLimit

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Semiclassical

variable {ε M L Y A : ℝ} {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} {Ψ : ℝ × ℝ → ℂ}

/-- 補題（中）：押さえの関数 -/
theorem dom_int (C Y : ℝ) : Integrable fun p : (ℝ × ℝ) × (ℝ × ℝ) => (C * ee p.1) * (Box Y).indicator (fun _ => (1 : ℝ)) p.2 := by
  have h : Integrable ((Box Y).indicator fun _ : ℝ × ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  exact (ee_int.const_mul C).prod_mul h

/-- 補題（中）：y が範囲にあるときの、ずらした e^{−|x|−|f|} -/
theorem ee_box {y : ℝ × ℝ} (hy : y ∈ Box Y) {c : ℝ} (hc : |c| ≤ ε) (q : ℝ × ℝ) : ee (q.1 + c * y.1, q.2 + c * y.2) ≤ Real.exp (ε * (2 * Y)) * ee q := by
  obtain ⟨y1, y2⟩ := Box_abs hy
  refine (ee_shift q _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (ee_pos q).le)
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hc y1 (abs_nonneg _) ((abs_nonneg _).trans hc)
  have h2 := mul_le_mul hc y2 (abs_nonneg _) ((abs_nonneg _).trans hc)
  linarith

/-- 補題（中）：三つの積の評価 -/
theorem tri_le (hb : Sym M L b) (hs : ∀ q y, y ∉ Box Y → b (q, y) = 0) (bd : ∀ q, ‖Ψ q‖ ≤ A * ee q) (A0 : 0 ≤ A) {c d : ℝ} (hc : |c| ≤ ε) (hd : |d| ≤ ε)
    (q' q y : ℝ × ℝ) :
    ‖b (q', y) * (Ψ (q.1 + c * y.1, q.2 + c * y.2) * (starRingEnd ℂ) (Ψ (q.1 + d * y.1, q.2 + d * y.2)))‖
      ≤ (M * (A * Real.exp (ε * (2 * Y))) ^ 2 * ee q) * (Box Y).indicator (fun _ => (1 : ℝ)) y := by
  by_cases hy : y ∈ Box Y
  · have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
    rw [indicator_of_mem hy, mul_one, norm_mul, norm_mul, RCLike.norm_conj]
    set K := A * Real.exp (ε * (2 * Y)) with hK
    have K0 : 0 ≤ K := by positivity
    have e0 := (ee_pos q).le
    have k1 : ‖Ψ (q.1 + c * y.1, q.2 + c * y.2)‖ ≤ K * ee q := by
      have := (bd _).trans (mul_le_mul_of_nonneg_left (ee_box hy hc q) A0)
      rw [hK]
      linarith
    have k2 : ‖Ψ (q.1 + d * y.1, q.2 + d * y.2)‖ ≤ K * ee q := by
      have := (bd _).trans (mul_le_mul_of_nonneg_left (ee_box hy hd q) A0)
      rw [hK]
      linarith
    have k3 := mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
    have k4 : K * ee q * (K * ee q) ≤ K ^ 2 * ee q := by
      have := mul_le_mul_of_nonneg_left (ee_le q) (by positivity : 0 ≤ K ^ 2 * ee q)
      linarith
    have := mul_le_mul (hb.bd (q', y)) (k3.trans k4) (by positivity) M0
    linarith
  · rw [hs _ _ hy, zero_mul, norm_zero, indicator_of_not_mem hy, mul_zero]

/-- 定理（重・主）：W_ε(b) = ⟨Ψ, T_bΨ⟩ -/
theorem wig_eq (hb : Sym M L b) (hs : ∀ q y, y ∉ Box Y → b (q, y) = 0) (hm : StronglyMeasurable Ψ) (bd : ∀ q, ‖Ψ q‖ ≤ A * ee q) (A0 : 0 ≤ A) (hε : 0 < ε) :
    wig volume (ε / 2) Ψ b = ∫ q, (starRingEnd ℂ) (Ψ q) * opT ε Y b Ψ q := by
  have cb := hb.c
  -- 可測性
  have mS : ∀ c : ℝ, StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => Ψ (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2) := fun c =>
    hm.comp_measurable (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2)).measurable
  have hc1 : |ε / 2| ≤ ε := by rw [_root_.abs_of_pos (by positivity)]; linarith
  have hc2 : |-(ε / 2)| ≤ ε := by rw [abs_neg]; exact hc1
  have hc3 : |ε| ≤ ε := (_root_.abs_of_pos hε).le
  have hc4 : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact hε.le
  set g : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun p => b (p.1, p.2) * (Ψ (p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2) * (starRingEnd ℂ) (Ψ (p.1.1 + -(ε / 2) * p.2.1, p.1.2 + -(ε / 2) * p.2.2))) with hg
  set H : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun p => b ((p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2), p.2)
    * (Ψ (p.1.1 + ε * p.2.1, p.1.2 + ε * p.2.2) * (starRingEnd ℂ) (Ψ (p.1.1 + 0 * p.2.1, p.1.2 + 0 * p.2.2))) with hH
  have ig : Integrable g := by
    refine Integrable.mono' (dom_int (M * (A * Real.exp (ε * (2 * Y))) ^ 2) Y) ?_ (Eventually.of_forall fun p => tri_le hb hs bd A0 hc1 hc2 p.1 p.1 p.2)
    exact (cb.stronglyMeasurable.mul ((mS _).mul (continuous_conj.comp_stronglyMeasurable (mS _)))).aestronglyMeasurable
  have iH : Integrable H := by
    refine Integrable.mono' (dom_int (M * (A * Real.exp (ε * (2 * Y))) ^ 2) Y) ?_ (Eventually.of_forall fun p => tri_le hb hs bd A0 hc3 hc4 _ p.1 p.2)
    have c1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => b ((p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2), p.2) := cb.comp (by fun_prop)
    exact (c1.stronglyMeasurable.mul ((mS _).mul (continuous_conj.comp_stronglyMeasurable (mS _)))).aestronglyMeasurable
  have e0 : wig volume (ε / 2) Ψ b = ∫ p, g p ∂((volume : Measure (ℝ × ℝ)).prod volume) := rfl
  have ig' : Integrable g ((volume : Measure (ℝ × ℝ)).prod volume) := ig
  have iH' : Integrable H ((volume : Measure (ℝ × ℝ)).prod volume) := iH
  rw [e0, integral_prod_symm _ ig']
  have e1 : ∀ y : ℝ × ℝ, ∫ q, g (q, y) = ∫ q, H (q, y) := fun y => by
    rw [← integral_add_right_eq_self (fun q => g (q, y)) ((ε / 2 * y.1, ε / 2 * y.2) : ℝ × ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hg, hH, Prod.fst_add, Prod.snd_add]
    have a1 : q + (ε / 2 * y.1, ε / 2 * y.2) = (q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2) := rfl
    have a2 : q.1 + ε / 2 * y.1 + ε / 2 * y.1 = q.1 + ε * y.1 := by ring
    have a3 : q.2 + ε / 2 * y.2 + ε / 2 * y.2 = q.2 + ε * y.2 := by ring
    have a4 : q.1 + ε / 2 * y.1 + -(ε / 2) * y.1 = q.1 + 0 * y.1 := by ring
    have a5 : q.2 + ε / 2 * y.2 + -(ε / 2) * y.2 = q.2 + 0 * y.2 := by ring
    rw [a1, a2, a3, a4, a5]
  simp only [e1]
  rw [integral_integral_symm (f := fun y q => H (q, y)) iH'.swap]
  rw [integral_prod _ iH']
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  show ∫ y, H (q, y) = (starRingEnd ℂ) (Ψ q) * opT ε Y b Ψ q
  have z : ∀ y, y ∉ Box Y → H (q, y) = 0 := fun y hy => by simp only [hH]; rw [hs _ _ hy, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z]
  unfold opT
  rw [← integral_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hH, zero_mul, add_zero, Prod.mk.eta]
  ring

end CFT.WavePacket
