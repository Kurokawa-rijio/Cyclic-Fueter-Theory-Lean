/-
  小さい部分 Ψ_r を足しても、W_ε(b) はほとんど変わらない（VI.8-B の道具）。

  Ψ = Ψ₀ + Ψ_r、|Ψ_r|² ≤ G（x > 0 のとき）、b は x ≥ x0 > εY/2 の外で 0 なら
  |W_ε(b)[Ψ] − W_ε(b)[Ψ₀]| ≤ M·m·((2/ε)∫G + ε∫|Ψ₀|²)（`wig_diff`）。
-/
import CFT.Quantum.PacketWigner

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Semiclassical

variable {ε M L Y A : ℝ} {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} {Ψ Ψ0 Ψr : ℝ × ℝ → ℂ} {G : ℝ × ℝ → ℝ}

/-- ずらした関数（定義） -/
noncomputable def shg (Y c : ℝ) (G : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := (Box Y).indicator (fun _ => (1 : ℝ)) p.2 * G (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2)

/-- 定理（中）：ずらした関数の積分 -/
theorem shg_int (hG : StronglyMeasurable G) (iG : Integrable G) (g0 : ∀ q, 0 ≤ G q) (Y c : ℝ) :
    Integrable (shg Y c G) ∧ ∫ p, shg Y c G p = mB Y * ∫ q, G q := by
  have m1 : StronglyMeasurable (shg Y c G) :=
    ((stronglyMeasurable_const.indicator measurableSet_Icc).comp_measurable measurable_snd).mul
      (hG.comp_measurable (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2)).measurable)
  have t : ∀ y : ℝ × ℝ, Integrable (fun q : ℝ × ℝ => G (q.1 + c * y.1, q.2 + c * y.2)) ∧ ∫ q : ℝ × ℝ, G (q.1 + c * y.1, q.2 + c * y.2) = ∫ q, G q := fun y =>
    ⟨iG.comp_add_right ((c * y.1, c * y.2) : ℝ × ℝ), integral_add_right_eq_self G ((c * y.1, c * y.2) : ℝ × ℝ)⟩
  have ind : ∀ y, 0 ≤ (Box Y).indicator (fun _ => (1 : ℝ)) y := fun y => indicator_nonneg (fun _ _ => zero_le_one) y
  have v : ∀ y : ℝ × ℝ, ∫ q, shg Y c G (q, y) = (Box Y).indicator (fun _ => (1 : ℝ)) y * ∫ q, G q := fun y => by
    show ∫ q : ℝ × ℝ, (Box Y).indicator (fun _ => (1 : ℝ)) y * G (q.1 + c * y.1, q.2 + c * y.2) = _
    rw [integral_mul_left, (t y).2]
  have iB : Integrable ((Box Y).indicator fun _ : ℝ × ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  have iT : Integrable (shg Y c G) ((volume : Measure (ℝ × ℝ)).prod volume) := by
    refine (integrable_prod_iff' m1.aestronglyMeasurable).2 ⟨Eventually.of_forall fun y => (t y).1.const_mul ((Box Y).indicator (fun _ => (1 : ℝ)) y), ?_⟩
    have e : ∀ y : ℝ × ℝ, ∫ q, ‖shg Y c G (q, y)‖ = (Box Y).indicator (fun _ => (1 : ℝ)) y * ∫ q, G q := fun y => by
      rw [← v]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      show ‖shg Y c G (q, y)‖ = shg Y c G (q, y)
      rw [Real.norm_eq_abs, _root_.abs_of_nonneg (show 0 ≤ shg Y c G (q, y) from mul_nonneg (ind _) (g0 _))]
    simp only [e]
    exact iB.mul_const _
  refine ⟨iT, ?_⟩
  have h := integral_prod_symm _ iT
  refine h.trans ?_
  simp only [v]
  rw [integral_mul_right, integral_indicator (show MeasurableSet (Box Y) from measurableSet_Icc), integral_const, smul_eq_mul, mul_one]
  rfl

/-- 補題（中）：四つの大きさの不等式 -/
theorem prod_le {a b' c d : ℂ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ‖a * (starRingEnd ℂ) d + b' * (starRingEnd ℂ) c + a * (starRingEnd ℂ) c‖ ≤ 1 / ε * (‖a‖ ^ 2 + ‖c‖ ^ 2) + ε / 2 * (‖b'‖ ^ 2 + ‖d‖ ^ 2) := by
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have k : ∀ x y : ℝ, x * y ≤ 1 / (2 * ε) * x ^ 2 + ε / 2 * y ^ 2 := fun x y => by
    have : 1 / (2 * ε) * x ^ 2 + ε / 2 * y ^ 2 - x * y = (x - ε * y) ^ 2 / (2 * ε) := by field_simp; ring
    have h2 : 0 ≤ (x - ε * y) ^ 2 / (2 * ε) := by positivity
    linarith
  have k1 := k ‖a‖ ‖d‖
  have k2 := k ‖c‖ ‖b'‖
  have k3 : ‖a‖ * ‖c‖ ≤ 1 / (2 * ε) * (‖a‖ ^ 2 + ‖c‖ ^ 2) := by
    have e1 : 1 / 2 ≤ 1 / (2 * ε) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have e2 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖c‖ ^ 2)
    nlinarith [sq_nonneg (‖a‖ - ‖c‖)]
  have e3 : 1 / ε = 1 / (2 * ε) + 1 / (2 * ε) := by field_simp; ring
  rw [e3]
  linarith

/-- 定理（重・主） -/
theorem wig_diff (hb : Sym M L b) (hs : ∀ q y, y ∉ Box Y → b (q, y) = 0) {x0 : ℝ} (hx : ∀ q y, q.1 < x0 → b (q, y) = 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hY : ε / 2 * Y < x0) (e : ∀ q, Ψ q = Ψ0 q + Ψr q) (m0 : StronglyMeasurable Ψ0) (mr : StronglyMeasurable Ψr) (bd : ∀ q, ‖Ψ0 q‖ ≤ A * ee q) (A0 : 0 ≤ A)
    (hG : StronglyMeasurable G) (iG : Integrable G) (g0 : ∀ q, 0 ≤ G q) (hr : ∀ q : ℝ × ℝ, 0 < q.1 → ‖Ψr q‖ ^ 2 ≤ G q) :
    ‖wig volume (ε / 2) Ψ b - wig volume (ε / 2) Ψ0 b‖ ≤ M * mB Y * (2 / ε * (∫ q, G q) + ε * ∫ q, ‖Ψ0 q‖ ^ 2) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
  have hc1 : |ε / 2| ≤ ε := by rw [_root_.abs_of_pos (by positivity)]; linarith
  have hc2 : |-(ε / 2)| ≤ ε := by rw [abs_neg]; exact hc1
  have i0 : Integrable fun q => ‖Ψ0 q‖ ^ 2 := by
    refine Integrable.mono' (ee_sq A) (m0.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd q) 2
  obtain ⟨j1, v1⟩ := shg_int hG iG g0 Y (ε / 2)
  obtain ⟨j2, v2⟩ := shg_int hG iG g0 Y (-(ε / 2))
  have mq : StronglyMeasurable fun q => ‖Ψ0 q‖ ^ 2 := m0.norm.pow 2
  obtain ⟨j3, v3⟩ := shg_int mq i0 (fun q => sq_nonneg _) Y (ε / 2)
  obtain ⟨j4, v4⟩ := shg_int mq i0 (fun q => sq_nonneg _) Y (-(ε / 2))
  have mS : ∀ (F : ℝ × ℝ → ℂ), StronglyMeasurable F → ∀ c : ℝ, StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => F (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2) := fun F hF c =>
    hF.comp_measurable (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2)).measurable
  have mg : ∀ (F : ℝ × ℝ → ℂ), StronglyMeasurable F → StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      b (p.1, p.2) * (F (p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2) * (starRingEnd ℂ) (F (p.1.1 + -(ε / 2) * p.2.1, p.1.2 + -(ε / 2) * p.2.2))) := fun F hF =>
    hb.c.stronglyMeasurable.mul ((mS F hF _).mul (continuous_conj.comp_stronglyMeasurable (mS F hF _)))
  have mΨ : StronglyMeasurable Ψ := by rw [show Ψ = fun q => Ψ0 q + Ψr q from funext e]; exact m0.add mr
  have ig0 : Integrable fun p : (ℝ × ℝ) × (ℝ × ℝ) => b (p.1, p.2) * (Ψ0 (p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2) * (starRingEnd ℂ) (Ψ0 (p.1.1 + -(ε / 2) * p.2.1, p.1.2 + -(ε / 2) * p.2.2))) :=
    Integrable.mono' (dom_int (M * (A * Real.exp (ε * (2 * Y))) ^ 2) Y) (mg Ψ0 m0).aestronglyMeasurable (Eventually.of_forall fun p => tri_le hb hs bd A0 hc1 hc2 p.1 p.1 p.2)
  set D : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun p => b (p.1, p.2) * (Ψ (p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2) * (starRingEnd ℂ) (Ψ (p.1.1 + -(ε / 2) * p.2.1, p.1.2 + -(ε / 2) * p.2.2)))
    - b (p.1, p.2) * (Ψ0 (p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2) * (starRingEnd ℂ) (Ψ0 (p.1.1 + -(ε / 2) * p.2.1, p.1.2 + -(ε / 2) * p.2.2))) with hD
  set U : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => M * (1 / ε * (shg Y (ε / 2) G p + shg Y (-(ε / 2)) G p) + ε / 2 * (shg Y (ε / 2) (fun q => ‖Ψ0 q‖ ^ 2) p + shg Y (-(ε / 2)) (fun q => ‖Ψ0 q‖ ^ 2) p)) with hU
  have iU : Integrable U := (((j1.add j2).const_mul (1 / ε)).add ((j3.add j4).const_mul (ε / 2))).const_mul M
  have le : ∀ p, ‖D p‖ ≤ U p := fun p => by
    obtain ⟨q, y⟩ := p
    by_cases hy : y ∈ Box Y
    · obtain ⟨y1, -⟩ := Box_abs hy
      by_cases hq : q.1 < x0
      · have z := hx q y hq
        simp only [hD, z, zero_mul, sub_zero, norm_zero]
        have ind : ∀ y, 0 ≤ (Box Y).indicator (fun _ => (1 : ℝ)) y := fun y => indicator_nonneg (fun _ _ => zero_le_one) y
        have n1 : ∀ c, 0 ≤ shg Y c G (q, y) := fun c => mul_nonneg (ind _) (g0 _)
        have n2 : ∀ c, 0 ≤ shg Y c (fun q => ‖Ψ0 q‖ ^ 2) (q, y) := fun c => mul_nonneg (ind _) (sq_nonneg _)
        have := n1 (ε / 2)
        have := n1 (-(ε / 2))
        have := n2 (ε / 2)
        have := n2 (-(ε / 2))
        positivity
      · have hq' := not_lt.1 hq
        have s1 : |ε / 2 * y.1| ≤ ε / 2 * Y := by rw [abs_mul, _root_.abs_of_pos (by positivity : 0 < ε / 2)]; exact mul_le_mul_of_nonneg_left y1 (by positivity)
        have s2 := abs_le.1 s1
        have r1 := hr (q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2) (by simp only; linarith)
        have r2 := hr (q.1 + -(ε / 2) * y.1, q.2 + -(ε / 2) * y.2) (by simp only; linarith)
        have eD : D (q, y) = b (q, y) * (Ψr (q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2) * (starRingEnd ℂ) (Ψ0 (q.1 + -(ε / 2) * y.1, q.2 + -(ε / 2) * y.2))
            + Ψ0 (q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2) * (starRingEnd ℂ) (Ψr (q.1 + -(ε / 2) * y.1, q.2 + -(ε / 2) * y.2))
            + Ψr (q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2) * (starRingEnd ℂ) (Ψr (q.1 + -(ε / 2) * y.1, q.2 + -(ε / 2) * y.2))) := by
          simp only [hD, e, map_add]
          ring
        rw [eD, norm_mul]
        refine mul_le_mul (hb.bd _) ((prod_le hε h1).trans ?_) (norm_nonneg _) M0
        unfold shg
        simp only [indicator_of_mem hy, one_mul]
        have := mul_le_mul_of_nonneg_left (add_le_add r1 r2) (by positivity : 0 ≤ 1 / ε)
        linarith
    · have z := hs q y hy
      simp only [hD, hU, z, zero_mul, sub_zero, norm_zero]
      unfold shg
      simp only [indicator_of_not_mem hy, zero_mul, add_zero, mul_zero, le_refl]
  have iD : Integrable D := Integrable.mono' iU ((mg Ψ mΨ).sub (mg Ψ0 m0)).aestronglyMeasurable (Eventually.of_forall le)
  have ig : Integrable fun p : (ℝ × ℝ) × (ℝ × ℝ) => b (p.1, p.2) * (Ψ (p.1.1 + ε / 2 * p.2.1, p.1.2 + ε / 2 * p.2.2) * (starRingEnd ℂ) (Ψ (p.1.1 + -(ε / 2) * p.2.1, p.1.2 + -(ε / 2) * p.2.2))) :=
    (iD.add ig0).congr (Eventually.of_forall fun p => by simp only [hD, Pi.add_apply]; ring)
  have e1 : wig volume (ε / 2) Ψ b - wig volume (ε / 2) Ψ0 b = ∫ p, D p := (integral_sub ig ig0).symm
  rw [e1]
  refine (norm_integral_le_of_norm_le iU (Eventually.of_forall le)).trans (le_of_eq ?_)
  have w1 : ∫ p, U p = M * (1 / ε * ((∫ p, shg Y (ε / 2) G p) + ∫ p, shg Y (-(ε / 2)) G p) + ε / 2 * ((∫ p, shg Y (ε / 2) (fun q => ‖Ψ0 q‖ ^ 2) p) + ∫ p, shg Y (-(ε / 2)) (fun q => ‖Ψ0 q‖ ^ 2) p)) := by
    have k1 : Integrable fun p => 1 / ε * (shg Y (ε / 2) G p + shg Y (-(ε / 2)) G p) := (j1.add j2).const_mul _
    have k2 : Integrable fun p => ε / 2 * (shg Y (ε / 2) (fun q => ‖Ψ0 q‖ ^ 2) p + shg Y (-(ε / 2)) (fun q => ‖Ψ0 q‖ ^ 2) p) := (j3.add j4).const_mul _
    rw [hU, integral_mul_left, integral_add k1 k2, integral_mul_left, integral_mul_left, integral_add j1 j2, integral_add j3 j4]
  rw [w1, v1, v2, v3, v4]
  ring

end CFT.WavePacket
