/-
  半古典極限の測度（VI.8）：まとめ。

  ε²G^{AB}∂_A∂_BΨ = UΨ の、各コンパクト集合の上で L² 有界な解の族 Ψ_k（ε_k → 0）で、W_{ε_k}(b) が（一つの部分列の上で）m(b) に収束するとき（`measure_emergence`）：
  位相空間 E × E* の上に測度 ν ≥ 0 があって、
      m(b) = ∫b̂ dν、  ν は O × E* の上にあり K × E* の上で有限、  ν のほとんどすべての点で h = 0、
      流れにそった b̂ の微分 D b̂ の積分は 0（Liouville の方程式の弱い形）。
-/
import CFT.Quantum.SemiclassicalMeasure
import CFT.Quantum.MeasureSupport
import CFT.Quantum.SemiclassicalExamples

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ}

theorem Family.seq (h : Family μ O e G U ε Ψ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : SeqL μ O (ε ∘ φ) (Ψ ∘ φ) where
  pos k := h.pos _
  lim := h.lim.comp hφ.tendsto_atTop
  c k := (h.sol _).c2.continuousOn
  bdd K hK hKO := by
    obtain ⟨B, hB⟩ := h.bdd K hK hKO
    exact ⟨B, fun k => hB _⟩

/-- −h/2 の Hamilton ベクトル場による b̂ の微分（定義） -/
noncomputable def Dh (μ : Measure E) (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (b : E × E → ℂ) (p : E × (E →L[ℝ] ℝ)) : ℂ :=
  deriv (fun t : ℝ => hat μ b (p.1 + t • vel e G p.2) (p.2 + t • ((1 / 2 : ℝ) • fderiv ℝ U p.1))) 0

theorem Dh_flow (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) (p : E × (E →L[ℝ] ℝ)) :
    hat μ (flowOp e G U b) p.1 p.2 = Complex.I * Dh μ e G U b p := by
  obtain ⟨d, h1, h2⟩ := hat_flow_point (μ := μ) (e := e) (G := G) hO hU hb p.1 p.2
  rw [h2]
  unfold Dh
  rw [h1.deriv]

/-- 定理（重・主）：極限の測度 -/
theorem measure_emergence (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (h : Family μ O e G U ε Ψ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : (E × E → ℂ) → ℂ} (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (E × (E →L[ℝ] ℝ)), (∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) ∧
      (∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν ∧ m b = ∫ p, hat μ b p.1 p.2 ∂ν) ∧
      (∀ᵐ p ∂ν, p.1 ∈ O ∧ sym e G U p.1 p.2 = 0) ∧
      ∀ b, Test O b → Integrable (Dh μ e G U b) ν ∧ ∫ p, Dh μ e G U b p ∂ν = 0 := by
  obtain ⟨ν, h1, h2, h3⟩ := semiclassical_measure (h.seq hφ) hO hm
  have te := (time_emergence hO hG hU h).2 φ m hφ hm
  refine ⟨ν, h2, h3, ?_, fun b hb => ?_⟩
  · refine shell_support hO hU h1 (fun b hb => (h3 b hb).1) fun b hb => ?_
    rw [← (h3 _ (shell_test hO hU hb)).2]
    exact (te b hb).1
  · obtain ⟨i, z⟩ := h3 _ (flow_test (e := e) (G := G) hO hU hb)
    rw [(te b hb).2] at z
    have ii : (fun p : E × (E →L[ℝ] ℝ) => hat μ (flowOp e G U b) p.1 p.2) = fun p => Complex.I * Dh μ e G U b p := funext fun p => Dh_flow hO hU hb p
    rw [ii] at i
    have z' : 0 = ∫ p, Complex.I * Dh μ e G U b p ∂ν := z.trans (congrArg (fun f => ∫ p, f p ∂ν) ii)
    rw [integral_mul_left] at z'
    refine ⟨?_, (mul_eq_zero.1 z'.symm).resolve_left Complex.I_ne_zero⟩
    have := i.const_mul (-Complex.I)
    refine this.congr (Eventually.of_forall fun p => ?_)
    show -Complex.I * (Complex.I * Dh μ e G U b p) = _
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

end CFT.Semiclassical

