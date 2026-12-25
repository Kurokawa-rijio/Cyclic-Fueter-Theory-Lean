import CFT.Foundations.HypothesisType
import CFT.Quantum.CoupledTensorModes
import CFT.Quantum.GaugePerturbation
import CFT.Quantum.GravitonHeadline
import CFT.Quantum.MixingSelection
import CFT.Quantum.ParityPullback
import CFT.Quantum.SchwarzianClassical
import CFT.Quantum.SchwarzianDensityHeadline
import CFT.Quantum.TensorMixingHeadline
import CFT.Quantum.TensorPerturbation
import CFT.Spherical.DumbbellC1InfiniteSequence
import CFT.Spherical.DumbbellClockSequence
import CFT.Spherical.DumbbellClosedSlice
import CFT.Spherical.DumbbellShapeHeadline

/-!
# 台帳の「完」の定理の仮定をみたす例（XIII.4-B・XV.9・XV.10-T・IX.29、手で作るもの）

例は、首の長さ 1 の閉じた切り口、時計 θ = x、帽子 Ω = cos η、n = 3 の TT テンソルである。
-/

open Real Set Filter

namespace CFT.NonemptyHandG

set_option maxHeartbeats 0

/-! ### 1. 時計と切り口 -/

theorem fE (t : ℝ) : HasDerivAt (fun t : ℝ => t) (rexp ((fun _ : ℝ => (0 : ℝ)) t)) t := by
  simpa using hasDerivAt_id' t
theorem c0 (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) t) t := hasDerivAt_const _ _
theorem clockId : DumbbellClock.IsClock fun x => x :=
  ⟨fun _ _ h => ⟨sub_nonneg.mpr h, le_rfl⟩, fun x _ => hasDerivAt_id' x⟩
noncomputable def b0 (k : ℤ) : EReal := (((k : ℝ) * π : ℝ) : EReal)
theorem adm0 : DumbbellClock.Adm b0 := by
  refine ⟨fun k => ?_, ⟨0, EReal.coe_ne_bot _⟩, 0, EReal.coe_ne_top _⟩
  unfold b0
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  push_cast
  linarith
theorem follows0 : DumbbellClock.Follows b0 fun x => x := fun _ _ => EReal.coe_le_coe_iff.symm
theorem slice1 : ∃ r rp : ℝ → ℝ, DumbbellClock.IsClosedSlice 1 (π * 1 + 1) r rp ∧ DumbbellClock.IsCapNeckCap 1 1 r :=
  (DumbbellClock.xiii4b_headline 1 one_pos).2.2.2.2.2.1.2.2.1 1 zero_le_one
theorem flatSin : DumbbellClock.IsClosedFlatSlice 1 π sin cos where
  pos := pi_pos
  der := fun x _ => (hasDerivAt_sin x).hasDerivWithinAt
  cont := continuous_cos.continuousOn
  flat := fun x _ => by
    have h := sin_sq_add_cos_sq x
    linear_combination (1 - cos x ^ 2) * h
  left := sin_zero
  right := sin_pi
  inner := fun _ h => sin_pos_of_pos_of_lt_pi h.1 h.2
theorem dsin (s : ℝ) : HasDerivAt (fun s => -sin s) (-cos s) s := (hasDerivAt_sin s).neg
theorem seqCos : DumbbellC1Seq.IsBiInfiniteComponentSequence 1 cos (fun x => -sin x) (fun n => (n : ℝ) * π)
    (fun n => ((n : ℝ) + 1) * π) := by
  have pp := pi_pos
  refine ⟨⟨hasDerivAt_cos, continuous_sin.neg, fun y => by
    have := sin_sq_add_cos_sq y
    linear_combination this⟩, fun n => ⟨⟨by linarith, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · beta_reduce
    rw [sin_int_mul_pi, neg_zero]
  · beta_reduce
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℤ) : ℝ) by push_cast; ring, sin_int_mul_pi, neg_zero]
  · intro y hy h
    obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp (neg_eq_zero.mp h)
    have h1 : (n : ℝ) * π < m * π := by rw [hm]; exact hy.1
    have h2 : (m : ℝ) * π < ((n : ℝ) + 1) * π := by rw [hm]; exact hy.2
    have h3 : (n : ℝ) < m := lt_of_mul_lt_mul_right h1 pp.le
    have h4 : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h2 pp.le
    have h5 : n < m := by exact_mod_cast h3
    have h6 : m < n + 1 := by exact_mod_cast h4
    omega
  · push_cast
    exact le_rfl
  · intro z hz
    have := hz.1.trans hz.2
    push_cast at this
    exact absurd this (lt_irrefl _)

/-! ### 2. 帽子の道 -/

theorem c1ne : cos (0 : ℝ) ≠ 0 := by simp
theorem ev (c : ℂ) {η : ℝ} : ∀ᶠ s in nhds η, HasDerivAt (fun _ : ℝ => c) ((fun _ : ℝ => (0 : ℂ)) s) s :=
  Eventually.of_forall fun _ => hasDerivAt_const _ _
theorem ev0 (c : ℂ) {η : ℝ} : HasDerivAt (fun _ : ℝ => c) 0 η := hasDerivAt_const _ _
theorem pc (c : ℂ) {η : ℝ} : Coupled.Path (fun _ => c) (fun _ => 0) (fun _ => 0) η := ⟨ev c, ev0 0⟩
noncomputable def Oc (s : ℝ) : ℂ := ((cos s : ℝ) : ℂ)
noncomputable def Oc1 (s : ℝ) : ℂ := ((-sin s : ℝ) : ℂ)
noncomputable def Oc2 (s : ℝ) : ℂ := ((-cos s : ℝ) : ℂ)
theorem Oc_d (s : ℝ) : HasDerivAt Oc (Oc1 s) s := (hasDerivAt_cos s).ofReal_comp
theorem Oc1_d (s : ℝ) : HasDerivAt Oc1 (Oc2 s) s := (dsin s).ofReal_comp
theorem pO {η : ℝ} : Coupled.Path Oc Oc1 Oc2 η := ⟨Eventually.of_forall Oc_d, Oc1_d η⟩
theorem O_ne : Oc 0 ≠ 0 := by simp [Oc]
theorem U_ne : (fun s => Oc s * Oc s) 0 ≠ 0 := mul_ne_zero O_ne O_ne
theorem U_d1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun s => Oc s * Oc s) ((fun s => Oc1 s * Oc s + Oc s * Oc1 s) s) s :=
  Eventually.of_forall fun s => (Oc_d s).mul (Oc_d s)
theorem U_d2 : HasDerivAt (fun s => Oc1 s * Oc s + Oc s * Oc1 s)
    ((fun s => (Oc2 s * Oc s + Oc1 s * Oc1 s) + (Oc1 s * Oc1 s + Oc s * Oc2 s)) 0) 0 :=
  ((Oc1_d 0).mul (Oc_d 0)).add ((Oc_d 0).mul (Oc1_d 0))
theorem s8 : ((√8 : ℝ) : ℂ) ^ 2 = 8 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### 3. n = 3 の TT テンソル -/

theorem curl3 : ∃ q, q ∈ TTS3.eigC 3 ∧ ∃ a b p, q a b p ≠ 0 := by
  obtain ⟨q, H, hne, hc⟩ := (TTS3.curl_spectrum 3).2 ⟨3, le_rfl, Or.inl (by norm_num)⟩
  exact ⟨q, And.intro H hc, hne⟩
theorem lap3 : ∃ q, TTS3.IsTT q ∧ (∃ a b p, q a b p ≠ 0) ∧
    ∀ a b p, TTS3.lapT q a b p = -(((3 : ℕ) : ℂ) ^ 2 - 3) * q a b p :=
  (TTS3.lapT_spectrum _).2 ⟨3, le_rfl, rfl⟩
theorem bgE {q : Fin 3 → Fin 3 → S3Dirac.S3 → ℂ} (H : TTS3.IsTT q) :
    Coupled.BackgroundE 2 (fun s => Oc s * Oc s) (fun _ => 1) (fun _ => 0) (fun _ => 1) q 0 :=
  (Coupled.background_iff (O2 := Oc2) (h1 := fun _ => 0) (h2 := fun _ => 0) (f1 := fun _ => 0) (f2 := fun _ => 0)
    (φ1 := fun _ => 0) (φ2 := fun _ => 0) H pO.d1 pO.d2 O_ne (ev 1) (ev0 0) (ev 0) (ev0 0) (ev 1) (ev0 0)).2
    ⟨by simp [Oc, Oc2], by simp [Oc, Oc1]⟩
def i0 : Graviton.GMode := ⟨0, ⟨0, by norm_num⟩⟩
theorem yy0 (f : S3Dirac.S3 → ℂ) (h : ∀ p, f p = 0) (k : ℂ) (p : S3Dirac.S3) :
    TTS3.Yd 0 (TTS3.Yd 0 f) p + TTS3.Yd 1 (TTS3.Yd 1 f) p + TTS3.Yd 2 (TTS3.Yd 2 f) p = k * f p := by
  rw [TTS3.Yd_zero_of (fun p => TTS3.Yd_zero_of h 0 p), TTS3.Yd_zero_of (fun p => TTS3.Yd_zero_of h 1 p),
    TTS3.Yd_zero_of (fun p => TTS3.Yd_zero_of h 2 p), h]
  ring
theorem xx0 (f : S3Dirac.S3 → ℂ) (h : ∀ p, f p = 0) (k : ℂ) (p : S3Dirac.S3) :
    S3Op.Xd 0 (S3Op.Xd 0 f) p + S3Op.Xd 1 (S3Op.Xd 1 f) p + S3Op.Xd 2 (S3Op.Xd 2 f) p = k * f p := by
  rw [TTS3.Xd_zero_of (fun p => TTS3.Xd_zero_of h 0 p), TTS3.Xd_zero_of (fun p => TTS3.Xd_zero_of h 1 p),
    TTS3.Xd_zero_of (fun p => TTS3.Xd_zero_of h 2 p), h]
  ring
theorem j0 (v : Fin 3 → S3Dirac.S3 → ℂ) (h : ∀ a p, v a p = 0) (k a : Fin 3) (p : S3Dirac.S3) : Mixing.jv k v a p = 0 := by
  unfold Mixing.jv
  rw [TTS3.Xd_zero_of (h a), h, h, h]
  ring
theorem jj0 (v : Fin 3 → S3Dirac.S3 → ℂ) (h : ∀ a p, v a p = 0) (k : ℂ) (a : Fin 3) (p : S3Dirac.S3) :
    Mixing.jv 0 (Mixing.jv 0 v) a p + Mixing.jv 1 (Mixing.jv 1 v) a p + Mixing.jv 2 (Mixing.jv 2 v) a p = k * v a p := by
  rw [j0 _ (fun a p => j0 v h 0 a p), j0 _ (fun a p => j0 v h 1 a p), j0 _ (fun a p => j0 v h 2 a p), h]
  ring

/-! ### 4. 例 -/

theorem nv_SchwEigen_ix29_headline : hyp% CFT.SchwEigen.ix29_headline := by
  nonvac_split
  · exact ⟨1, one_pos, fun t => t, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fE, c0, c0, c0, 0, trivial⟩
  · exact ⟨1, one_pos, fun t => t, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fE, c0, c0, c0, trivial⟩
  · exact ⟨1, one_pos, fun t => t, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fE, c0, c0, c0, 0, fun _ => by simp, 0, trivial⟩

theorem nv_SchwClassical_eom_iff : hyp% CFT.SchwClassical.eom_iff :=
  ⟨fun t => t, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 1, one_ne_zero, fE, c0, c0, c0, trivial⟩

theorem nv_SchwClassical_energy : hyp% CFT.SchwClassical.energy :=
  ⟨fun t => t, fun _ => 0, fun _ => 0, fun _ => 0, 1, 0, one_ne_zero, fE, c0, c0, fun _ => by simp, 0, trivial⟩

theorem nv_DumbbellClock_xiii4b_headline : hyp% CFT.DumbbellClock.xiii4b_headline := by
  obtain ⟨r, rp, h1, h2⟩ := slice1
  nonvac_split
  · exact ⟨1, one_pos, fun x => x, fun x => x, clockId, clockId, fun _ => rfl, fun _ => rfl, trivial⟩
  · exact ⟨1, one_pos, b0, adm0, trivial⟩
  · exact ⟨1, one_pos, b0, fun x => x, clockId, follows0, 0, 0, trivial⟩
  · exact ⟨1, one_pos, π, sin, cos, flatSin, trivial⟩
  · exact ⟨1, one_pos, _, r, rp, h1, trivial⟩
  · exact ⟨1, one_pos, π * 1 + 1, 1, r, rp, h1, one_pos, rfl, h2, trivial⟩
  · exact ⟨1, one_pos, 1, 1, 0, 1, 0, 0, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, trivial⟩
  · exact ⟨1, one_pos, 1, 0, 0, 1, 0, 1, one_ne_zero, one_ne_zero, by norm_num, by simp, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, one_pos, 1, 0, one_ne_zero, by norm_num, trivial⟩

theorem nv_DumbbellClock_clock_unique : hyp% CFT.DumbbellClock.clock_unique :=
  ⟨1, one_pos, fun x => x, fun x => x, clockId, clockId, fun _ => rfl, fun _ => rfl, trivial⟩

theorem nv_DumbbellClock_seq_to_clock : hyp% CFT.DumbbellClock.seq_to_clock :=
  ⟨b0, adm0, trivial⟩

theorem nv_DumbbellClock_neck_iff : hyp% CFT.DumbbellClock.neck_iff :=
  ⟨b0, fun x => x, clockId, follows0, 0, 0, trivial⟩

theorem nv_DumbbellClock_flat_slice : hyp% CFT.DumbbellClock.flat_slice :=
  ⟨1, π, sin, cos, one_pos, flatSin, trivial⟩

theorem nv_DumbbellClock_closed_slice : hyp% CFT.DumbbellClock.closed_slice := by
  obtain ⟨r, rp, h1, h2⟩ := slice1
  exact ⟨1, _, r, rp, one_pos, h1, trivial⟩

theorem nv_DumbbellClock_not_c2 : hyp% CFT.DumbbellClock.not_c2 := by
  obtain ⟨r, rp, h1, h2⟩ := slice1
  exact ⟨1, π * 1 + 1, 1, r, rp, one_pos, h1, one_pos, rfl, h2, trivial⟩

theorem nv_DumbbellClock_disc_of_direction : hyp% CFT.DumbbellClock.disc_of_direction :=
  ⟨1, 0, 0, 1, 0, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, by simp, by norm_num, by norm_num, trivial⟩

theorem nv_DumbbellC1Seq_dumbbell_c1_infinite_sequence_assembly : hyp% CFT.DumbbellC1Seq.dumbbell_c1_infinite_sequence_assembly := by
  nonvac_split
  · exact ⟨1, cos, fun x => -sin x, fun n => (n : ℝ) * π, fun n => ((n : ℝ) + 1) * π, one_pos, seqCos, trivial⟩
  · exact ⟨1, cos, fun x => -sin x, fun n => (n : ℝ) * π, fun n => ((n : ℝ) + 1) * π, one_pos, seqCos, 0, 0, trivial⟩
  · exact ⟨1, cos, fun x => -sin x, fun n => (n : ℝ) * π, fun n => ((n : ℝ) + 1) * π, one_pos, seqCos, 0, trivial⟩
  · exact ⟨1, cos, fun x => -sin x, fun n => (n : ℝ) * π, fun n => ((n : ℝ) + 1) * π, one_pos, seqCos, 0, trivial⟩

theorem nv_Graviton_xv9_headline : hyp% CFT.Graviton.xv9_headline := by
  obtain ⟨q, H, hne, hl⟩ := lap3
  obtain ⟨ρ, P, hB⟩ := Graviton.background_exists H hasDerivAt_cos dsin (ev 1) (ev0 0) (η := 0) c1ne
  obtain ⟨ρ', P', hB'⟩ := (Graviton.xv9_headline.2.2.2.1.2.2.2.2 i0 0 0 cos (fun s => -sin s) hasDerivAt_cos dsin 0 c1ne).1
  nonvac_split
  · exact ⟨3, q, H, hne, hl, cos, fun s => -sin s, fun _ => 1, fun _ => 0, hasDerivAt_cos, dsin, 0, 0, ev 1, ev0 0, c1ne, trivial⟩
  · exact ⟨3, q, H, hne, hl, cos, fun s => -sin s, fun _ => 1, fun _ => 0, hasDerivAt_cos, dsin, 0, 0, ev 1, ev0 0, c1ne, ρ, P, hB,
      fun _ => 0, fun _ => 0, fun _ _ => 0, trivial⟩
  · exact ⟨i0, i0, trivial⟩
  · exact ⟨i0, 0, 0, 0, trivial⟩
  · exact ⟨i0, i0, 0, 0, trivial⟩
  · exact ⟨i0, 0, 0, trivial⟩
  · exact ⟨i0, 0, 0, 0, trivial⟩
  · exact ⟨i0, 0, 0, cos, fun s => -sin s, hasDerivAt_cos, dsin, 0, c1ne, trivial⟩
  · exact ⟨i0, 0, 0, cos, fun s => -sin s, hasDerivAt_cos, dsin, 0, c1ne, ρ', P', hB', trivial⟩
  · exact ⟨i0, trivial⟩

theorem nv_Graviton_tensor_equation : hyp% CFT.Graviton.tensor_equation := by
  obtain ⟨q, H, hne, hl⟩ := lap3
  obtain ⟨ρ, P, hB⟩ := Graviton.background_exists H hasDerivAt_cos dsin (ev 1) (ev0 0) (η := 0) c1ne
  exact ⟨cos, fun s => -sin s, fun _ => 1, fun _ => 0, q, H, hne, 3, hl, hasDerivAt_cos, dsin, 0, ev 1, 0, ev0 0, c1ne, ρ, P, hB,
    fun _ => 0, fun _ => 0, fun _ _ => 0, trivial⟩

theorem nv_Graviton_mu_equation : hyp% CFT.Graviton.mu_equation :=
  ⟨cos, fun s => -sin s, fun _ => 1, fun _ => 0, hasDerivAt_cos, dsin, 0, ev 1, 0, ev0 0, c1ne, 3, trivial⟩

theorem nv_TensorPert_linear_einstein : hyp% CFT.TensorPert.linear_einstein := by
  obtain ⟨q, H, hne, hl⟩ := lap3
  obtain ⟨ρ, P, hB⟩ := Graviton.background_exists H hasDerivAt_cos dsin (ev 1) (ev0 0) (η := 0) c1ne
  exact ⟨fun s => Oc s * Oc s, fun s => Oc1 s * Oc s + Oc s * Oc1 s, fun s => (Oc2 s * Oc s + Oc1 s * Oc1 s) + (Oc1 s * Oc1 s + Oc s * Oc2 s), fun _ => 1, fun _ => 0, fun _ => 0, q, H, hne, _, hl, 0, U_d1, U_d2, ev 1, ev0 0, U_ne, ρ, P, hB,
    fun _ => 0, fun _ => 0, fun _ _ => 0, trivial⟩

theorem nv_TensorPert_einT_deriv : hyp% CFT.TensorPert.einT_deriv := by
  obtain ⟨q, H, ⟨a, b, p, -⟩, -⟩ := lap3
  exact ⟨fun s => Oc s * Oc s, fun s => Oc1 s * Oc s + Oc s * Oc1 s, fun s => (Oc2 s * Oc s + Oc1 s * Oc1 s) + (Oc1 s * Oc1 s + Oc s * Oc2 s), fun _ => 1, fun _ => 0, fun _ => 0, q, H, 0, U_d1, U_d2, ev 1, ev0 0, U_ne, p, 0, 0, trivial⟩

theorem nv_Graviton_gq_orth : hyp% CFT.Graviton.gq_orth :=
  ⟨i0, i0, trivial⟩

theorem nv_Coupled_xv10t_headline : hyp% CFT.Coupled.xv10t_headline := by
  obtain ⟨q, H, hne⟩ := curl3
  obtain ⟨a, b, p, hp⟩ := id hne
  nonvac_split
  · exact ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, trivial⟩
  · exact ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, fun _ _ => 0, fun _ => S3Op.Sm.const 0, fun _ p => yy0 _ (fun _ => rfl) _ p, fun a p => jj0 _ (fun _ _ => rfl) _ a p, trivial⟩
  · exact ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, fun _ => 0, S3Op.Sm.const 0, fun p => yy0 _ (fun _ => rfl) _ p, fun p => xx0 _ (fun _ => rfl) _ p, trivial⟩
  · exact ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, fun _ _ => LinearMap.id, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩
  · exact ⟨3, le_rfl, 0, Submodule.zero_mem _, Submodule.zero_mem _, trivial⟩
  · exact ⟨3, 2, q, H, hne, Oc, Oc1, Oc2, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, 0, pO, O_ne, pc 0, pc 1, pc 1, trivial⟩
  · exact ⟨3, 2, q, H, hne, Oc, Oc1, Oc2, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, 0, pO, O_ne, pc 0, pc 1, pc 1, bgE H.1, trivial⟩
  · exact ⟨3, q, H, hne, 1, 0, one_ne_zero, c1ne, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, pc 1, pc 1, trivial⟩
  · exact ⟨3, q, H, hne, 1, 0, one_ne_zero, c1ne, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, pc 1, pc 1, ((√8 : ℝ) : ℂ), s8, trivial⟩
  · exact ⟨3, q, H, trivial⟩
  · exact ⟨3, q, H, a, b, p, trivial⟩
  · exact ⟨1, 0, 0, 0, 2, one_ne_zero, by norm_num, trivial⟩

theorem nv_Coupled_coupled_equations : hyp% CFT.Coupled.coupled_equations := by
  obtain ⟨q, H, hne⟩ := curl3
  exact ⟨fun s => Oc s * Oc s, fun s => Oc1 s * Oc s + Oc s * Oc1 s, fun s => (Oc2 s * Oc s + Oc1 s * Oc1 s) + (Oc1 s * Oc1 s + Oc s * Oc2 s), fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, q, 3, 2, H, hne, 0, U_d1, U_d2, ev 1, ev0 0, U_ne, ev 0, ev0 0, ev 1, ev0 0, bgE H.1, trivial⟩

theorem nv_Coupled_cap_equations : hyp% CFT.Coupled.cap_equations := by
  obtain ⟨q, H, hne⟩ := curl3
  exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, q, 3, H, hne, 1, 0, one_ne_zero, c1ne, pc 1, pc 1, ((√8 : ℝ) : ℂ), s8, trivial⟩

theorem nv_Coupled_parity_solution : hyp% CFT.Coupled.parity_solution := by
  obtain ⟨q, H, hne⟩ := curl3
  exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, Oc, Oc1, Oc2, q, 3, 2, H, hne, 0, pO, O_ne, pc 1, pc 0, pc 1, bgE H.1, trivial⟩

theorem nv_Coupled_background_iff : hyp% CFT.Coupled.background_iff := by
  obtain ⟨q, H, hne⟩ := curl3
  exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, q, 2, Oc, Oc1, Oc2, H.1, 0, pO.d1, pO.d2, O_ne, ev 1, ev0 0, ev 0, ev0 0, ev 1, ev0 0, trivial⟩

theorem nv_Parity_pull_mem : hyp% CFT.Parity.pull_mem := by
  obtain ⟨q, H, hne⟩ := curl3
  exact ⟨3, q, H, trivial⟩

theorem nv_Parity_dT_pull : hyp% CFT.Parity.dT_pull := by
  obtain ⟨q, H, a, b, p, -⟩ := curl3
  exact ⟨q, H.1, a, b, p, trivial⟩

theorem nv_Mixing_selection_rule : hyp% CFT.Mixing.selection_rule :=
  ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, fun _ _ => LinearMap.id, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩

theorem nv_Mixing_same_numbers : hyp% CFT.Mixing.same_numbers :=
  ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, trivial⟩

theorem nv_Mixing_lower_index_none : hyp% CFT.Mixing.lower_index_none :=
  ⟨⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, fun _ _ => 0, fun _ => S3Op.Sm.const 0, fun _ p => yy0 _ (fun _ => rfl) _ p, fun a p => jj0 _ (fun _ _ => rfl) _ a p, trivial⟩, ⟨3, le_rfl, ((3 : ℕ) : ℂ), Or.inl rfl, fun _ => 0, S3Op.Sm.const 0, fun p => yy0 _ (fun _ => rfl) _ p, fun p => xx0 _ (fun _ => rfl) _ p, trivial⟩⟩

theorem nv_GaugePert_ymT_deriv : hyp% CFT.GaugePert.ymT_deriv := by
  obtain ⟨q, H, a, b, p, -⟩ := curl3
  exact ⟨fun s => Oc s * Oc s, fun s => Oc1 s * Oc s + Oc s * Oc1 s, fun s => (Oc2 s * Oc s + Oc1 s * Oc1 s) + (Oc1 s * Oc1 s + Oc s * Oc2 s), fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, q, H.1, 0, U_d1, U_d2, ev 1, ev0 0, U_ne, ev 0, ev0 0, ev 1, ev0 0, p, 1, 0, by decide, trivial⟩

theorem nv_Coupled_tmT_deriv : hyp% CFT.Coupled.tmT_deriv := by
  obtain ⟨q, H, a, b, p, -⟩ := curl3
  exact ⟨fun s => Oc s * Oc s, fun s => Oc1 s * Oc s + Oc s * Oc1 s, fun s => (Oc2 s * Oc s + Oc1 s * Oc1 s) + (Oc1 s * Oc1 s + Oc s * Oc2 s), fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, q, H.1, 0, U_d1, U_d2, ev 1, ev0 0, U_ne, ev 0, ev0 0, ev 1, ev0 0, p, 0, 0, trivial⟩

end CFT.NonemptyHandG
