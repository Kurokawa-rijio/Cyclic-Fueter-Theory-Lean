/-
  観測量の期待値：Ψ₀ からΨ への差し替え（VI.8-C の道具）。

  T = T₀ + T_r、Ψ = Ψ₀ + Ψ_r で、T₀・T_r が x ≤ 0 で 0、|Ψ_r|² ≤ G（x > 0）、|T_r|² ≤ G′ のとき
  |∫conjΨ·T − ∫conjΨ₀·T₀| ≤ (1/ε)(∫G + ∫G′) + (ε/2)(∫|T₀|² + ∫|Ψ₀|²)（`obs_diff`）。
-/
import CFT.Quantum.PacketRealize

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex

variable {ε : ℝ} {Ψ Ψ0 Ψr T T0 Tr : ℝ × ℝ → ℂ} {G G' : ℝ × ℝ → ℝ}

/-- 2 乗可積分な可測関数（定義） -/
structure Sq2 (F : ℝ × ℝ → ℂ) : Prop where
  m : StronglyMeasurable F
  i : Integrable fun q => ‖F q‖ ^ 2

/-- 補題（軽）：二つの積は可積分 -/
theorem Sq2.mul {F H : ℝ × ℝ → ℂ} (h : Sq2 F) (h' : Sq2 H) : Integrable fun q => (starRingEnd ℂ) (F q) * H q := by
  refine Integrable.mono' (h.i.add h'.i) ((continuous_conj.comp_stronglyMeasurable h.m).mul h'.m).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [norm_mul, RCLike.norm_conj]
  show ‖F q‖ * ‖H q‖ ≤ ‖F q‖ ^ 2 + ‖H q‖ ^ 2
  nlinarith [sq_nonneg (‖F q‖ - ‖H q‖), sq_nonneg ‖F q‖, sq_nonneg ‖H q‖]

/-- 定理（中・主） -/
theorem obs_diff (hε : 0 < ε) (h1 : ε ≤ 1) (e : ∀ q, Ψ q = Ψ0 q + Ψr q) (e' : ∀ q, T q = T0 q + Tr q) (s0 : Sq2 Ψ0) (t0 : Sq2 T0) (mr : StronglyMeasurable Ψr)
    (mt : StronglyMeasurable Tr) (z0 : ∀ q : ℝ × ℝ, q.1 ≤ 0 → T0 q = 0) (zr : ∀ q : ℝ × ℝ, q.1 ≤ 0 → Tr q = 0) (iG : Integrable G) (iG' : Integrable G')
    (g0 : ∀ q, 0 ≤ G q) (g0' : ∀ q, 0 ≤ G' q) (hr : ∀ q : ℝ × ℝ, 0 < q.1 → ‖Ψr q‖ ^ 2 ≤ G q) (hr' : ∀ q : ℝ × ℝ, 0 < q.1 → ‖Tr q‖ ^ 2 ≤ G' q) :
    Integrable (fun q => (starRingEnd ℂ) (Ψ q) * T q) ∧ ‖(∫ q, (starRingEnd ℂ) (Ψ q) * T q) - ∫ q, (starRingEnd ℂ) (Ψ0 q) * T0 q‖
      ≤ 1 / ε * ((∫ q, G' q) + ∫ q, G q) + ε / 2 * ((∫ q, ‖T0 q‖ ^ 2) + ∫ q, ‖Ψ0 q‖ ^ 2) := by
  have i0 := s0.mul t0
  set D : ℝ × ℝ → ℂ := fun q => (starRingEnd ℂ) (Ψ q) * T q - (starRingEnd ℂ) (Ψ0 q) * T0 q with hD
  have iU : Integrable fun q => 1 / ε * (G' q + G q) + ε / 2 * (‖T0 q‖ ^ 2 + ‖Ψ0 q‖ ^ 2) := ((iG'.add iG).const_mul _).add ((t0.i.add s0.i).const_mul _)
  have le : ∀ q, ‖D q‖ ≤ 1 / ε * (G' q + G q) + ε / 2 * (‖T0 q‖ ^ 2 + ‖Ψ0 q‖ ^ 2) := fun q => by
    by_cases hq : 0 < q.1
    · have eD : D q = Tr q * (starRingEnd ℂ) (Ψ0 q) + T0 q * (starRingEnd ℂ) (Ψr q) + Tr q * (starRingEnd ℂ) (Ψr q) := by
        simp only [hD, e, e', map_add]
        ring
      rw [eD]
      refine (prod_le hε h1).trans ?_
      have := mul_le_mul_of_nonneg_left (add_le_add (hr' q hq) (hr q hq)) (by positivity : 0 ≤ 1 / ε)
      linarith
    · have hq' := not_lt.1 hq
      have eD : D q = 0 := by simp only [hD, e', z0 q hq', zr q hq', add_zero, mul_zero, sub_self]
      rw [eD, norm_zero]
      have := g0 q
      have := g0' q
      positivity
  have mΨ : StronglyMeasurable Ψ := by rw [show Ψ = fun q => Ψ0 q + Ψr q from funext e]; exact s0.m.add mr
  have mT : StronglyMeasurable T := by rw [show T = fun q => T0 q + Tr q from funext e']; exact t0.m.add mt
  have iD : Integrable D := Integrable.mono' iU (((continuous_conj.comp_stronglyMeasurable mΨ).mul mT).sub ((continuous_conj.comp_stronglyMeasurable s0.m).mul t0.m)).aestronglyMeasurable
    (Eventually.of_forall le)
  have iT : Integrable fun q => (starRingEnd ℂ) (Ψ q) * T q := (iD.add i0).congr (Eventually.of_forall fun q => by simp only [hD, Pi.add_apply]; ring)
  refine ⟨iT, ?_⟩
  rw [← integral_sub iT i0]
  refine (norm_integral_le_of_norm_le iU (Eventually.of_forall le)).trans (le_of_eq ?_)
  have k1 : Integrable fun q => 1 / ε * (G' q + G q) := (iG'.add iG).const_mul _
  have k2 : Integrable fun q => ε / 2 * (‖T0 q‖ ^ 2 + ‖Ψ0 q‖ ^ 2) := (t0.i.add s0.i).const_mul _
  rw [integral_add k1 k2, integral_mul_left, integral_mul_left, integral_add iG' iG, integral_add t0.i s0.i]

end CFT.WavePacket
