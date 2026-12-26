/-
  極限の測度は拘束面 h = 0 の上にある（VI.8）。

  すべての試験関数で ∫(−h b̂)dν = 0 なら、b を「(i) の試験関数」に取り直して ∫h² b̂1 dν = 0、b̂1 ≥ 0（`b1_hat`）。
  よって h = 0 が ν のほとんどすべての点で成り立つ（`shell_support`）。
-/
import CFT.Quantum.MeasurePositive

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ν : Measure (E × (E →L[ℝ] ℝ))}

/-- 定理（重）：一点の近くで -/
theorem shell_near (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν)
    (hs : ∀ b, Test O b → ∫ p, hat μ (shellOp e G U b) p.1 p.2 ∂ν = 0) {p0 : E × (E →L[ℝ] ℝ)} (h0 : p0.1 ∈ O) :
    ∃ N ∈ 𝓝 p0, ∀ᵐ p ∂ν, p ∈ N → sym e G U p.1 p.2 = 0 := by
  obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds h0)
  let χ : ContDiffBump p0.1 := ⟨r / 2, r, half_pos r0, half_lt_self r0⟩
  have t1 : Test O (b1 μ p0.2 χ) := b1_test χ hr
  have t2 := shell_test (e := e) (G := G) hO hU t1
  have t3 := shell_test (e := e) (G := G) hO hU t2
  have e1 : ∀ p : E × (E →L[ℝ] ℝ), hat μ (shellOp e G U (shellOp e G U (b1 μ p0.2 χ))) p.1 p.2 = ((sym e G U p.1 p.2 ^ 2 * (χ p.1 * (Jp μ p0.2 p.2).re ^ 2) : ℝ) : ℂ) := fun p => by
    rw [hat_shell hO hU t2, hat_shell hO hU t1, b1_hat]
    push_cast
    ring
  have i := hi _ t3
  have z := hs _ t2
  simp only [e1] at i z
  have i' : Integrable (fun p : E × (E →L[ℝ] ℝ) => sym e G U p.1 p.2 ^ 2 * (χ p.1 * (Jp μ p0.2 p.2).re ^ 2)) ν := by
    exact i.re.congr (Eventually.of_forall fun p => Complex.ofReal_re _)
  have z' : ∫ p : E × (E →L[ℝ] ℝ), sym e G U p.1 p.2 ^ 2 * (χ p.1 * (Jp μ p0.2 p.2).re ^ 2) ∂ν = 0 := by
    have h1 := integral_ofReal (𝕜 := ℂ) (μ := ν) (f := fun p : E × (E →L[ℝ] ℝ) => sym e G U p.1 p.2 ^ 2 * (χ p.1 * (Jp μ p0.2 p.2).re ^ 2))
    exact Complex.ofReal_eq_zero.1 (h1.symm.trans z)
  have nn : 0 ≤ fun p : E × (E →L[ℝ] ℝ) => sym e G U p.1 p.2 ^ 2 * (χ p.1 * (Jp μ p0.2 p.2).re ^ 2) := fun p =>
    mul_nonneg (sq_nonneg _) (mul_nonneg χ.nonneg (sq_nonneg _))
  have ae := (integral_eq_zero_iff_of_nonneg nn i').1 z'
  refine ⟨ball p0.1 r ×ˢ {P | Jp μ p0.2 P ≠ 0}, prod_mem_nhds (ball_mem_nhds _ r0) ((isOpen_ne_fun J_cont continuous_const).mem_nhds J_pos), ?_⟩
  filter_upwards [ae] with p hp hN
  have h1 : 0 < χ p.1 := χ.pos_of_mem_ball hN.1
  have h2 : (Jp μ p0.2 p.2).re ≠ 0 := fun h => hN.2 (by rw [J_real, h, Complex.ofReal_zero])
  have h3 : sym e G U p.1 p.2 ^ 2 * (χ p.1 * (Jp μ p0.2 p.2).re ^ 2) = 0 := hp
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero h1.ne' (pow_ne_zero 2 h2)))

/-- 定理（重・主）：ν は h = 0 の上にある -/
theorem shell_support (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (hν : ν (Oᶜ ×ˢ univ) = 0) (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν)
    (hs : ∀ b, Test O b → ∫ p, hat μ (shellOp e G U b) p.1 p.2 ∂ν = 0) : ∀ᵐ p ∂ν, p.1 ∈ O ∧ sym e G U p.1 p.2 = 0 := by
  have a : ν {p : E × (E →L[ℝ] ℝ) | p.1 ∈ O ∧ sym e G U p.1 p.2 ≠ 0} = 0 := by
    refine measure_null_of_locally_null _ fun p0 h0 => ?_
    obtain ⟨N, hN, h⟩ := shell_near hO hU hi hs h0.1
    refine ⟨N ∩ {p : E × (E →L[ℝ] ℝ) | p.1 ∈ O ∧ sym e G U p.1 p.2 ≠ 0}, inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 h)
    exact fun hh => hp.2.2 (hh hp.1)
  have b : ∀ᵐ p ∂ν, p.1 ∈ O := by
    refine measure_mono_null (fun p hp => ?_) hν
    exact ⟨hp, mem_univ _⟩
  filter_upwards [b, measure_zero_iff_ae_nmem.1 a] with p h1 h2
  exact ⟨h1, not_not.1 fun h => h2 ⟨h1, h⟩⟩

end CFT.Semiclassical
