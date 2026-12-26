/-
  流れにそった b̂ の二次の展開（VI.8、流れによる不変の道具）。

  X(q, P) = (−GP, ½dU(q)) を −h/2 の Hamilton ベクトル場、S_t をその流れとすると、試験関数 b について
      |b̂(S_h z) − b̂(z) − h·D(z)| ≤ Mh²、  D = −i(flowOp b)^
  で、M は z によらない（`hat_second`）。(flowOp b)^ と (flowOp²b)^ が有界だから。
-/
import CFT.Quantum.MollEst
import CFT.Quantum.MeasureMain
import CFT.Foundations.LipFlow

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {S : ℝ → E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)}

/-- −h/2 の Hamilton ベクトル場（定義） -/
noncomputable def Xh (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (z : E × (E →L[ℝ] ℝ)) : E × (E →L[ℝ] ℝ) := (vel e G z.2, (1 / 2 : ℝ) • fderiv ℝ U z.1)

theorem Fl.flow (h : Fl (Xh e G U) S) (z : E × (E →L[ℝ] ℝ)) : Flow e G U (fun t => (S t z).1) (fun t => (S t z).2) where
  dq t := (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t (h.der z t)
  dP t := (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t (h.der z t)

theorem hat_bd {b : E × E → ℂ} (hb : Test O b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ q p, ‖hat μ b q p‖ ≤ M := by
  obtain ⟨M, L, Y, Q, sb, -⟩ := test_sb hb
  refine ⟨M * mb μ Y, mul_nonneg sb.M0 ENNReal.toReal_nonneg, fun q p => ?_⟩
  obtain ⟨P, rfl⟩ := dl_surj p
  rw [← bT_hat]
  exact bT_bd sb q P

/-- 補題（中）：一次の微分 -/
theorem hat_der (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) (h : Fl (Xh e G U) S) (z : E × (E →L[ℝ] ℝ)) (t : ℝ) :
    HasDerivAt (fun t => hat μ b (S t z).1 (S t z).2) (-Complex.I * hat μ (flowOp e G U b) (S t z).1 (S t z).2) t := by
  obtain ⟨d, h1, h2⟩ := hat_flow (μ := μ) hO hU hb (Fl.flow h z) t
  have e1 : -Complex.I * hat μ (flowOp e G U b) (S t z).1 (S t z).2 = d := by
    rw [h2, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [e1]
  exact h1

/-- 定理（重・主）：二次の展開 -/
theorem hat_second (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) (h : Fl (Xh e G U) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : E × (E →L[ℝ] ℝ)) (t : ℝ), 0 ≤ t →
      ‖hat μ b (S t z).1 (S t z).2 - hat μ b z.1 z.2 - (t : ℂ) * (-Complex.I * hat μ (flowOp e G U b) z.1 z.2)‖ ≤ M * t ^ 2 := by
  have t1 := flow_test (e := e) (G := G) hO hU hb
  have t2 := flow_test (e := e) (G := G) hO hU t1
  obtain ⟨M, M0, hM⟩ := hat_bd (μ := μ) t2
  refine ⟨M, M0, fun z t ht => ?_⟩
  set D : ℝ → ℂ := fun s => -Complex.I * hat μ (flowOp e G U b) (S s z).1 (S s z).2 with hD
  have d1 : ∀ s, HasDerivAt D (-Complex.I * (-Complex.I * hat μ (flowOp e G U (flowOp e G U b)) (S s z).1 (S s z).2)) s := fun s =>
    (hat_der (μ := μ) hO hU t1 h z s).const_mul _
  have b1 : ∀ s, 0 ≤ s → ‖D s - D 0‖ ≤ M * s := fun s hs => by
    have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (a := 0) (b := s) (C := M) (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul]; exact hM _ _) s (right_mem_Icc.2 hs)
    rwa [sub_zero] at k
  have d2 : ∀ s, HasDerivAt (fun s : ℝ => hat μ b (S s z).1 (S s z).2 - (s : ℂ) * D 0) (D s - D 0) s := fun s => by
    have a1 := hat_der (μ := μ) hO hU hb h z s
    have a2 : HasDerivAt (fun s : ℝ => (s : ℂ) * D 0) (1 * D 0) s := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (D 0)
    rw [one_mul] at a2
    exact a1.sub a2
  have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => hat μ b (S s z).1 (S s z).2 - (s : ℂ) * D 0) (a := 0) (b := t) (C := M * t) (fun x _ => (d2 x).hasDerivWithinAt)
    (fun x hx => (b1 x hx.1).trans (mul_le_mul_of_nonneg_left hx.2.le M0)) t (right_mem_Icc.2 ht)
  have e0 : S 0 z = z := h.zero z
  have eD : D 0 = -Complex.I * hat μ (flowOp e G U b) z.1 z.2 := by simp only [hD, e0]
  simp only [e0, Complex.ofReal_zero, zero_mul, sub_zero] at k
  rw [← eD]
  calc _ = ‖hat μ b (S t z).1 (S t z).2 - (t : ℂ) * D 0 - hat μ b z.1 z.2‖ := by congr 1; ring
    _ ≤ M * t * t := k
    _ = M * t ^ 2 := by ring

end CFT.Semiclassical

