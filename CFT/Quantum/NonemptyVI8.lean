/-
  VI.8 の定理の仮定をみたす例。

  一様な宇宙（E = ℝ × ℝ、O = (0, 1) × ℝ）の解の族、f が動く軌道、0 でない試験関数を使う。
-/
import CFT.Quantum.SemiclassicalFinal
import CFT.Foundations.HypothesisType

namespace CFT.NonemptyVI8

open MeasureTheory Set Filter Topology Metric CFT.Semiclassical CFT.WavePacket CFT.HypothesisType

theorem haar2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- 領域（定義） -/
def O1 : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
theorem O1_open : IsOpen O1 := isOpen_Ioo.prod isOpen_univ
theorem O1_mem : ((1 / 2, 1) : ℝ × ℝ) ∈ O1 := ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩

/-- 0 でない試験関数 -/
theorem test1 : ∃ b, Test O1 b ∧ b ≠ 0 := by
  haveI := haar2
  let χ : ContDiffBump ((1 / 2, 1) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have t : Test O1 (b1 volume 0 χ) := b1_test χ fun q hq => by
    have h1 : dist q.1 (1 / 2) ≤ 1 / 4 := (le_max_left _ _).trans hq
    rw [Real.dist_eq] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  refine ⟨_, t, fun h0 => ?_⟩
  have h1 := b1_hat (μ := (volume : Measure (ℝ × ℝ))) (P0 := 0) (P := 0) χ (1 / 2, 1)
  have h2 : hat volume (b1 volume 0 χ) (1 / 2, 1) 0 = 0 := by rw [h0]; unfold hat; simp
  rw [h2, χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), one_mul] at h1
  have h3 : (Jp volume (0 : ℝ × ℝ →L[ℝ] ℝ) 0).re ^ 2 = 0 := (Complex.ofReal_eq_zero.1 h1.symm)
  refine J_pos (μ := (volume : Measure (ℝ × ℝ))) (P0 := 0) ?_
  rw [J_real, pow_eq_zero_iff two_ne_zero |>.1 h3, Complex.ofReal_zero]

/-- 解の族と極限 -/
theorem fam1 : ∃ (ε : ℕ → ℝ) (Ψ : ℕ → ℝ × ℝ → ℂ) (φ : ℕ → ℕ) (m : ((ℝ × ℝ) × (ℝ × ℝ) → ℂ) → ℂ), Family volume O1 e2 G2 U2 ε Ψ ∧ StrictMono φ ∧
    ∀ b, Test O1 b → Tendsto (fun k => wig volume (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b)) := by
  haveI := haar2
  obtain ⟨ε, Ψ, h, -⟩ := uniform_family_exists one_pos
  obtain ⟨φ, m, hφ, hm⟩ := (time_emergence O1_open G2_symm (fun n => U2_smooth n _) h).1
  exact ⟨ε, Ψ, φ, m, h, hφ, hm⟩

theorem nv_time_emergence : hyp% CFT.Semiclassical.time_emergence := by
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  obtain ⟨b, hb, -⟩ := test1
  exact ⟨⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, Fin 2, inferInstance, O1, e2, G2, U2, ε, Ψ, O1_open, G2_symm, fun n => U2_smooth n _, h, trivial⟩,
    ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, Fin 2, inferInstance, O1, e2, G2, U2, ε, Ψ, O1_open, G2_symm, fun n => U2_smooth n _, h, φ, m, hφ, hm, b, hb, trivial⟩⟩

theorem nv_uniform_time_emergence : hyp% CFT.Semiclassical.uniform_time_emergence := by
  obtain ⟨b, hb, -⟩ := test1
  have h0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hl : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hB : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ O1 → ∃ B, ∀ k : ℕ, ∫ q in K, ‖(fun (_ : ℕ) (_ : ℝ × ℝ) => (0 : ℂ)) k q‖ ^ 2 ≤ B := fun K _ _ => ⟨0, fun k => by simp⟩
  refine ⟨⟨O1, O1_open, _, h0, hl, fun _ _ => 0, fun k => contDiffOn_const, fun k q _ => by simp, hB, trivial⟩,
    ⟨O1, O1_open, _, h0, hl, fun _ _ => 0, fun k => contDiffOn_const, fun k q _ => by simp, hB, id, fun _ => 0, strictMono_id, fun b _ => ?_, b, hb, trivial⟩⟩
  refine tendsto_const_nhds.congr fun k => ?_
  unfold wig two
  simp

theorem nv_hat_shell : hyp% CFT.Semiclassical.hat_shell := by
  obtain ⟨b, hb, -⟩ := test1
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, Fin 2, inferInstance, O1, e2, G2, U2, inferInstance, inferInstance, inferInstance, volume, haar2, O1_open, fun n => U2_smooth n _, b, hb, 0, 0, trivial⟩

theorem nv_hat_flow_point : hyp% CFT.Semiclassical.hat_flow_point := by
  obtain ⟨b, hb, -⟩ := test1
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, Fin 2, inferInstance, O1, e2, G2, U2, O1_open, fun n => U2_smooth n _, b, hb, 0, 0, trivial⟩

theorem nv_limit_measure_full : hyp% CFT.Semiclassical.limit_measure_full := by
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, Fin 2, inferInstance, O1, e2, G2, U2, ε, Ψ, O1_open, G2_symm, fun n => U2_smooth n _, h, φ, hφ, m, hm, trivial⟩

theorem nv_uniform_measure : hyp% CFT.Semiclassical.uniform_measure := ⟨1, one_pos, trivial⟩
theorem nv_uniform_family_exists : hyp% CFT.Semiclassical.uniform_family_exists := ⟨1, one_pos, trivial⟩
theorem nv_uniform_flow_exists : hyp% CFT.Semiclassical.uniform_flow_exists := ⟨(1, 1), 0, trivial⟩
theorem nv_moving_orbit : hyp% CFT.Semiclassical.moving_orbit := trivial
theorem nv_window_exists : hyp% CFT.Semiclassical.window_exists := ⟨2, 1, 1, ⟨one_pos, one_lt_two⟩, one_pos, trivial⟩

theorem U2_dif (q : ℝ × ℝ) : DifferentiableAt ℝ U2 q :=
  ((U2_smooth 1 univ).differentiableOn le_rfl).differentiableAt univ_mem

theorem nv_flow_conserves : hyp% CFT.Semiclassical.flow_conserves := by
  obtain ⟨q, P, h, -⟩ := moving_orbit
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, Fin 2, inferInstance, e2, G2, U2, G2_symm, q, P, h, fun η => U2_dif _, 0, trivial⟩

theorem nv_uniform_flow : hyp% CFT.Semiclassical.uniform_flow := by
  obtain ⟨q, P, h, -⟩ := moving_orbit
  exact ⟨q, P, h, 0, trivial⟩

theorem nv_uniform_factor : hyp% CFT.Semiclassical.uniform_factor := by
  obtain ⟨q, P, h, -⟩ := moving_orbit
  exact ⟨q, P, h, 0, trivial⟩

theorem nv_lapse_reparam : hyp% CFT.Semiclassical.lapse_reparam := by
  obtain ⟨q, P, h, h0, -⟩ := moving_orbit
  have d := fun η => flow_conserves G2_symm h (fun η => U2_dif _) η
  have c : ∀ η, sym e2 G2 U2 (q η) (P η) = 0 := fun η =>
    (is_const_of_deriv_eq_zero (fun η => (d η).differentiableAt) (fun η => (d η).deriv) η 0).trans h0
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, Fin 2, inferInstance, e2, G2, U2, inferInstance, inferInstance, inferInstance, q, P, h, fun _ => 2, fun η => differentiableAt_const _, fun t => 2 * t,
    fun t => by simpa using (hasDerivAt_id t).const_mul (2 : ℝ), c, 0, trivial⟩

theorem nv_orbit_clock : hyp% CFT.WavePacket.orbit_clock := by
  obtain ⟨q, P, h, h0, hx, -⟩ := moving_orbit
  exact ⟨q, P, h, h0, Or.inl hx, trivial⟩

theorem nv_orbit_measure : hyp% CFT.Semiclassical.orbit_measure := by
  obtain ⟨q, P, h, h0, hx, -⟩ := moving_orbit
  exact ⟨q, P, h, h0, Or.inl hx, trivial⟩

/-- 流れによる不変の仮定をみたす、f が動く流れ（T > 0） -/
theorem nv_flow_invariant : hyp% CFT.Semiclassical.flow_invariant := by
  haveI := haar2
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  obtain ⟨ν, h1, h2, -, h4⟩ := measure_emergence O1_open G2_symm (fun n => U2_smooth n _) h hφ hm
  obtain ⟨q, P, hf, hq, -⟩ := uniform_flow_exists (1 / 2, 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have cq : Continuous q := continuous_iff_continuousAt.2 fun η => (hf.dq η).continuousAt
  obtain ⟨T, T0, hT⟩ := nhds_basis_closedBall.mem_iff.1 (cq.continuousAt.preimage_mem_nhds (O1_open.mem_nhds (hq ▸ O1_mem : q 0 ∈ O1)))
  have sub : ∀ t ∈ Icc 0 T, q t ∈ O1 := fun t ht => hT (by rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2)
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, Fin 2, inferInstance, O1, q '' Icc 0 T, e2, G2, U2, ν, O1_open, fun n => U2_smooth n _, h1,
    fun b hb => (h2 b hb).1, fun b hb => ?_, T, T0.le, {(q 0, P 0)}, measurableSet_singleton _, isCompact_Icc.image cq, ?_, fun _ t => (q t, P t), fun z hz => (mem_singleton_iff.1 hz).symm,
    fun z _ t _ => ((hf.dq t).prod (hf.dP t)).hasDerivWithinAt, fun z _ t ht => mem_image_of_mem q ht, trivial⟩
  · have ii : (fun p : (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ) => hat volume (flowOp e2 G2 U2 b) p.1 p.2) = fun p => Complex.I * Dh volume e2 G2 U2 b p := funext fun p => Dh_flow O1_open (fun n => U2_smooth n _) hb p
    rw [ii, integral_mul_left, (h4 b hb).2, mul_zero]
  · rintro _ ⟨t, ht, rfl⟩; exact sub t ht

end CFT.NonemptyVI8

