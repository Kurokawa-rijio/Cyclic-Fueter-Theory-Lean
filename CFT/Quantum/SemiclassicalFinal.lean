/-
  VI.8 の見出し：半古典極限の測度と、一様な宇宙での例。

  （1）`limit_measure_full`：解の族の極限 m は m(b) = ∫b̂ dν、ν ≥ 0。ν は O × E* の上にあり、h = 0 が ν のほとんどすべての点で成り立ち、
       流れが O のコンパクト集合の中にとどまる間 ν(A_T) = ν(A)
  （2）`uniform_measure`：一様な宇宙では、そのような族と極限と ν がある
  （3）`orbit_measure`：古典の軌道を実現する族の極限の測度は、軌道の上の長さ dη の測度で、全体の質量は π
  （4）`moving_orbit`：f が動く軌道の例（x(0) = 1、f(0) = 1、f′(0) = 1）
-/
import CFT.Quantum.InvLocal
import CFT.Quantum.SemiclassicalClock

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.WavePacket

section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ}

/-- 流れによる不変（定義）：[0, T] の間 O のコンパクト集合の中にとどまる流れで測度が変わらない -/
def FlowInv (O : Set E) (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (ν : Measure (E × (E →L[ℝ] ℝ))) : Prop :=
  ∀ (T : ℝ) (A : Set (E × (E →L[ℝ] ℝ))) (K : Set E) (γ : E × (E →L[ℝ] ℝ) → ℝ → E × (E →L[ℝ] ℝ)), 0 ≤ T → MeasurableSet A → IsCompact K → K ⊆ O →
    (∀ z ∈ A, γ z 0 = z) → (∀ z ∈ A, ∀ t ∈ Icc 0 T, HasDerivWithinAt (γ z) (vel e G (γ z t).2, (1 / 2 : ℝ) • fderiv ℝ U (γ z t).1) (Icc 0 T) t) →
    (∀ z ∈ A, ∀ t ∈ Icc 0 T, (γ z t).1 ∈ K) → ν ((fun z => γ z T) '' A) = ν A

/-- 定理（重・主）：極限の測度 -/
theorem limit_measure_full (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (h : Family μ O e G U ε Ψ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : (E × E → ℂ) → ℂ} (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (E × (E →L[ℝ] ℝ)), (∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) ∧
      (∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν ∧ m b = ∫ p, hat μ b p.1 p.2 ∂ν) ∧
      (∀ᵐ p ∂ν, p.1 ∈ O ∧ sym e G U p.1 p.2 = 0) ∧ FlowInv O e G U ν := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := measure_emergence hO hG hU h hφ hm
  refine ⟨ν, h1, h2, h3, fun T A K γ hT hA hK hKO g0 gd gK => ?_⟩
  refine flow_invariant (μ := μ) hO hU h1 (fun b hb => (h2 b hb).1) (fun b hb => ?_) hT hA hK hKO g0 gd gK
  have ii : (fun p : E × (E →L[ℝ] ℝ) => hat μ (flowOp e G U b) p.1 p.2) = fun p => Complex.I * Dh μ e G U b p := funext fun p => Dh_flow hO hU hb p
  rw [ii, integral_mul_left, (h4 b hb).2, mul_zero]

/-- 補題（中）：b̂ は位相空間の上で連続 -/
theorem hat_cont {b : E × E → ℂ} (hb : Test O b) : Continuous fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2 := by
  obtain ⟨M, L, Y, Q, sb, -⟩ := test_sb hb
  have s : Function.Surjective (ta : E × Vn E → E × (E →L[ℝ] ℝ)) := fun p => by
    obtain ⟨P, hP⟩ := dl_surj p.2
    exact ⟨(p.1, P), Prod.ext rfl hP⟩
  have q := (ta_emb (E := E)).isClosedMap.isQuotientMap ta_emb.continuous s
  refine q.continuous_iff.2 ((bT_cont (μ := μ) sb).congr fun x => ?_)
  exact bT_hat b x.1 x.2

end General

/-- 定理（中・主）：一様な宇宙での存在 -/
theorem uniform_measure {R : ℝ} (hR : 0 < R) : ∃ (ε : ℕ → ℝ) (Ψ : ℕ → ℝ × ℝ → ℂ) (φ : ℕ → ℕ) (m : ((ℝ × ℝ) × (ℝ × ℝ) → ℂ) → ℂ) (ν : Measure ((ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ))),
    Family volume (Ioo 0 R ×ˢ univ) e2 G2 U2 ε Ψ ∧ StrictMono φ ∧ (∀ K, IsCompact K → K ⊆ Ioo 0 R ×ˢ univ → ν (K ×ˢ univ) < ⊤) ∧
      (∀ b, Test (Ioo 0 R ×ˢ univ) b → Tendsto (fun k => wig volume (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b)) ∧ Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ) => hat volume b p.1 p.2) ν ∧ m b = ∫ p, hat volume b p.1 p.2 ∂ν) ∧
      (∀ᵐ p ∂ν, p.1 ∈ Ioo 0 R ×ˢ (univ : Set ℝ) ∧ sym e2 G2 U2 p.1 p.2 = 0) ∧ FlowInv (Ioo 0 R ×ˢ univ) e2 G2 U2 ν := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hO : IsOpen (Ioo 0 R ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨ε, Ψ, h, -⟩ := uniform_family_exists hR
  obtain ⟨φ, m, hφ, hm⟩ := (time_emergence hO G2_symm (fun n => U2_smooth n _) h).1
  obtain ⟨ν, h1, h2, h3, h4⟩ := limit_measure_full hO G2_symm (fun n => U2_smooth n _) h hφ hm
  exact ⟨ε, Ψ, φ, m, ν, h, hφ, h1, fun b hb => ⟨hm b hb, h2 b hb⟩, h3, h4⟩

/-- 定理（重・主）：軌道を実現する族の極限の測度。全体の質量は π -/
theorem orbit_measure {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (h : Flow e2 G2 U2 q P) (h0 : sym e2 G2 U2 (q 0) (P 0) = 0) (hx : (q 0).1 ≠ 0 ∨ P 0 (1, 0) ≠ 0) :
    ∃ (R η0 : ℝ) (Ψ : ℝ → ℝ × ℝ → ℂ), 0 < R ∧ (∀ η, (q η).1 = R * Real.cos (η - η0)) ∧ (∀ ε, 0 < ε → Wdw ε (Ψ ε)) ∧
      ((volume.restrict (Ioc (η0 - Real.pi / 2) (η0 + Real.pi / 2))).map fun η => (q η, P η)) univ = ENNReal.ofReal Real.pi ∧
      ∀ b, Test Opos b → Tendsto (fun ε => wig volume (ε / 2) (Ψ ε) b) (𝓝[>] 0)
        (𝓝 (∫ p, hat volume b p.1 p.2 ∂((volume.restrict (Ioc (η0 - Real.pi / 2) (η0 + Real.pi / 2))).map fun η => (q η, P η)))) := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨R, η0, hR, x, Ψ, h1, h2⟩ := orbit_realized h h0 hx
  have c : Continuous fun η => (q η, P η) := (continuous_iff_continuousAt.2 fun η => (h.dq η).continuousAt).prod_mk (continuous_iff_continuousAt.2 fun η => (h.dP η).continuousAt)
  refine ⟨R, η0, Ψ, hR, x, h1, ?_, fun b hb => ?_⟩
  · rw [Measure.map_apply c.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
    congr 1; ring
  · rw [integral_map c.aemeasurable (hat_cont hb).aestronglyMeasurable, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact h2 b hb

/-- 定理（軽・主）：f が動く軌道の例 -/
theorem moving_orbit : ∃ (q : ℝ → ℝ × ℝ) (P : ℝ → ℝ × ℝ →L[ℝ] ℝ), Flow e2 G2 U2 q P ∧ sym e2 G2 U2 (q 0) (P 0) = 0 ∧ (q 0).1 ≠ 0 ∧
    q 0 = (1, 1) ∧ HasDerivAt (fun η => (q η).2) 1 0 := by
  obtain ⟨q, P, h, hq, hP⟩ := uniform_flow_exists (1, 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have u := uniform_flow h 0
  refine ⟨q, P, h, u.2.2.2.2.2 ?_, ?_, hq, ?_⟩
  · rw [hq, hP]; simp
  · rw [hq]; exact one_ne_zero
  · have := u.2.1
    rw [hP] at this
    simpa using this

/-- 定理（軽）：窓の例。どの x₀ ∈ (0, R) と幅 w > 0 にも窓がある -/
theorem window_exists {R x0 w : ℝ} (hx : x0 ∈ Ioo 0 R) (hw : 0 < w) : ∃ χ, Win R χ ∧ (∃ x, χ x ≠ 0) ∧ ∀ x, χ x ≠ 0 → |x - x0| < w := by
  have r0 : 0 < min (min x0 (R - x0)) w / 2 := by
    have := hx.1; have := sub_pos.2 hx.2; positivity
  set r := min (min x0 (R - x0)) w / 2
  have r1 : r < x0 := by
    have : min (min x0 (R - x0)) w ≤ x0 := (min_le_left _ _).trans (min_le_left _ _)
    have := hx.1
    show min (min x0 (R - x0)) w / 2 < x0
    linarith
  have r2 : r < R - x0 := by
    have : min (min x0 (R - x0)) w ≤ R - x0 := (min_le_left _ _).trans (min_le_right _ _)
    have := sub_pos.2 hx.2
    show min (min x0 (R - x0)) w / 2 < R - x0
    linarith
  have r3 : r < w := by
    have : min (min x0 (R - x0)) w ≤ w := min_le_right _ _
    show min (min x0 (R - x0)) w / 2 < w
    linarith
  let χ : ContDiffBump x0 := ⟨r / 2, r, half_pos r0, half_lt_self r0⟩
  refine ⟨χ, ⟨χ.contDiff, χ.hasCompactSupport, ?_, fun x => χ.nonneg⟩, ⟨x0, ?_⟩, fun x hx' => ?_⟩
  · rw [χ.tsupport_eq]
    intro x hx'
    have h1 := abs_le.1 (by simpa [Real.dist_eq] using hx' : |x - x0| ≤ r)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rw [χ.one_of_mem_closedBall (mem_closedBall_self (half_pos r0).le)]; exact one_ne_zero
  · have h1 : x ∈ Function.support χ := hx'
    rw [χ.support_eq, mem_ball, Real.dist_eq] at h1
    exact h1.trans r3

end CFT.Semiclassical
