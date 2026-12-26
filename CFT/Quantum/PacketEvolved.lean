/-
  f の側の波束 u_η = Σ_{i∈s}c_ie^{iν_iη}χ_i は、古典の軌道の点 (c(η), P(η)) に集まっている（VI.8-B の道具）。

  定理（`uw_loc`）：|η| ≤ π で、∫(f − c(η))²|u_η|² も ∫|εu_η′ − iP(η)u_η|² も K₀e^{(4B+3)π}ε 以下。
  定理（`uw_inner`）：∫conj(u_η′)u_η = Σ|c_i|²e^{iν_i(η−η′)}。
-/
import CFT.Quantum.PacketGauss
import CFT.Quantum.PacketSpread

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy

variable {ε : ℝ} {ι : Type}

/-- 波束 u_η とその微分（定義） -/
noncomputable def uw (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η : ℝ) : ℝ → ℂ := cx (cb s 1 (cA ε S.E α β) S.χ η) (cb s 1 (cB ε S.E α β) S.χ η)
noncomputable def uw1 (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η : ℝ) : ℝ → ℂ := cx (cb s 1 (cA ε S.E α β) S.χ1 η) (cb s 1 (cB ε S.E α β) S.χ1 η)

/-- 係数 c_ie^{iν_iη}（定義） -/
noncomputable def gm (S : Eig ε ι) (α β : ι → ℝ) (i : ι) (η : ℝ) : ℂ := (α i + β i * I) * cexp ((nu ε S.E i * η : ℝ) * I)

theorem gm_eq (S : Eig ε ι) (α β : ι → ℝ) (i : ι) (η : ℝ) : gm S α β i η = cA ε S.E α β i η + cB ε S.E α β i η * I := by
  unfold gm cA cB
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  push_cast
  linear_combination ((β i : ℂ) * Complex.sin (nu ε S.E i * η)) * I_sq

theorem uw_eq (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η f : ℝ) : uw S s α β η f = ∑ i ∈ s, gm S α β i η * S.χ i f := by
  unfold uw cx cb
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gm_eq, Pi.one_apply, ofReal_one]
  ring

/-- 補題（軽）：conj(c_ie^{iνη′})c_ie^{iνη} = |c_i|²e^{iν(η−η′)} -/
theorem gm_conj (S : Eig ε ι) (α β : ι → ℝ) (i : ι) (η η' : ℝ) :
    (starRingEnd ℂ) (gm S α β i η') * gm S α β i η = ((α i ^ 2 + β i ^ 2 : ℝ) : ℂ) * cexp ((nu ε S.E i * (η - η') : ℝ) * I) := by
  have e : cexp ((nu ε S.E i * (η - η') : ℝ) * I) = cexp (-((nu ε S.E i * η' : ℝ) * I)) * cexp ((nu ε S.E i * η : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold gm
  rw [e, map_mul, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]
  simp only [mul_neg]
  generalize cexp (-((nu ε S.E i * η' : ℝ) * I)) = A
  generalize cexp ((nu ε S.E i * η : ℝ) * I) = A'
  push_cast
  linear_combination (-(β i : ℂ) ^ 2 * A * A') * I_sq

/-- 定理（中・主）：波束どうしの内積 -/
theorem uw_inner (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η η' : ℝ) :
    ∫ f, (starRingEnd ℂ) (uw S s α β η' f) * uw S s α β η f = ∑ i ∈ s, ((α i ^ 2 + β i ^ 2 : ℝ) : ℂ) * cexp ((nu ε S.E i * (η - η') : ℝ) * I) := by
  classical
  have dχ : ∀ i, De 1 (S.χ i) := fun i => De.of (S.D0 i) (S.b0 i)
  have e : ∀ f, (starRingEnd ℂ) (uw S s α β η' f) * uw S s α β η f
      = ∑ i ∈ s, ∑ j ∈ s, (starRingEnd ℂ) (gm S α β i η') * gm S α β j η * ((S.χ i f * S.χ j f : ℝ) : ℂ) := fun f => by
    rw [uw_eq, uw_eq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_ofReal]
    push_cast
    ring
  have i0 : ∀ i j, Integrable fun f => (starRingEnd ℂ) (gm S α β i η') * gm S α β j η * ((S.χ i f * S.χ j f : ℝ) : ℂ) := fun i j =>
    ((((dχ i).mul11 (dχ j)).int ((S.cont i).mul (S.cont j))).ofReal).const_mul _
  rw [integral_congr_ae (Eventually.of_forall e), integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => i0 i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ fun j _ => i0 i j]
  have v : ∀ j, ∫ f, (starRingEnd ℂ) (gm S α β i η') * gm S α β j η * ((S.χ i f * S.χ j f : ℝ) : ℂ)
      = if i = j then (starRingEnd ℂ) (gm S α β i η') * gm S α β j η else 0 := fun j => by
    have r : ∫ f, ((S.χ i f * S.χ j f : ℝ) : ℂ) = ((∫ f, S.χ i f * S.χ j f : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_left, r, S.orth_int]
    split_ifs <;> simp
  simp only [v]
  rw [Finset.sum_ite_eq, if_pos hi, gm_conj]

/-- 補題（中）：u_η の大きさ -/
theorem uw_norm (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η : ℝ) : ∫ f, ‖uw S s α β η f‖ ^ 2 = ∑ i ∈ s, (α i ^ 2 + β i ^ 2) := by
  have h := uw_inner S s α β η η
  have e : ∀ f, (starRingEnd ℂ) (uw S s α β η f) * uw S s α β η f = ((‖uw S s α β η f‖ ^ 2 : ℝ) : ℂ) := fun f => by
    rw [mul_comm, mul_conj, normSq_eq_abs, ← Complex.norm_eq_abs]
  simp only [e, sub_self, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  have r : ∫ f, ((‖uw S s α β η f‖ ^ 2 : ℝ) : ℂ) = ((∫ f, ‖uw S s α β η f‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [r, ← ofReal_sum] at h
  exact_mod_cast h

/-- 定理（重・主）：u_η は軌道の点に集まっている -/
theorem uw_loc (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (hε : 0 < ε) {c P : ℝ → ℝ} {B : ℝ} (hc : ∀ η, HasDerivAt c (-P η) η)
    (hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η) (bc : ∀ η, |c η| ≤ B) (bP : ∀ η, |P η| ≤ B) (h1 : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1) {K : ℝ}
    (hK : ∫ f, dens ε (c 0) (P 0) (S.ps α s f) (S.ps β s f) (S.ps1 α s f) (S.ps1 β s f) f ≤ K * ε) :
    ∃ C, ∀ η, |η| ≤ Real.pi → Loc C ε (K * Real.exp ((4 * B + 3) * Real.pi)) (c η) (P η) (uw S s α β η) (uw1 S s α β η) := by
  have hW := finite_wave s S.E α β S.χ S.χ1 hε.ne' (fun i _ => S.d0 i) (fun i _ => S.d1 i)
  have hs := finite_small s S.E α β S.χ S.χ1 (ε := ε) S.D0 (fun i _ => S.b0 i) (fun i _ => S.b1 i)
  set C := ∑ i ∈ s, (1 + |S.E i|) * (|α i| + |β i|) * S.D i
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bc 0)
  have z0 : Gm ε c P (cb s 1 (cA ε S.E α β) S.χ) (cb s 1 (cB ε S.E α β) S.χ) (cb s 1 (cA ε S.E α β) S.χ1) (cb s 1 (cB ε S.E α β) S.χ1) 0
      = ∫ f, dens ε (c 0) (P 0) (S.ps α s f) (S.ps β s f) (S.ps1 α s f) (S.ps1 β s f) f := by
    unfold Gm
    have a0 : ∀ i, cA ε S.E α β i 0 = α i := fun i => by unfold cA; simp
    have b0 : ∀ i, cB ε S.E α β i 0 = β i := fun i => by unfold cB; simp
    unfold cb Eig.ps Eig.ps1
    simp only [a0, b0, Pi.one_apply, one_mul]
  obtain ⟨K1, -, dB⟩ := (dm_dens (ε := ε) hs bc bP).two
  refine ⟨2 * C, fun η hη => ?_⟩
  have iD := int_of_bound (dens_cont hW (c η) (P η) η).aestronglyMeasurable (dB η (mem_univ _))
  have g : Gm ε c P (cb s 1 (cA ε S.E α β) S.χ) (cb s 1 (cB ε S.E α β) S.χ) (cb s 1 (cA ε S.E α β) S.χ1) (cb s 1 (cB ε S.E α β) S.χ1) η
      ≤ K * Real.exp ((4 * B + 3) * Real.pi) * ε := by
    have k := growth_G hε.ne' hW hs hc hP bc bP η
    rw [z0] at k
    have q0 : 0 ≤ ∫ f, dens ε (c 0) (P 0) (S.ps α s f) (S.ps β s f) (S.ps1 α s f) (S.ps1 β s f) f := integral_nonneg fun f => dens_nonneg _ _ _ _ _ _ _ _
    refine k.trans ?_
    have m := mul_le_mul hK (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hη (by linarith : 0 ≤ 4 * B + 3))) (Real.exp_pos _).le (q0.trans hK)
    linarith
  obtain ⟨-, -, c3, c4, -, -⟩ := hW.cont η
  refine ⟨by linarith [hs.C0], fun x => cx_deriv (hW.fa η x) (hW.fb η x), ?_, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · unfold uw1 cx
    fun_prop
  · have := cx_le (hs.a η x) (hs.b η x)
    unfold uw
    linarith
  · have := cx_le (hs.a1 η x) (hs.b1 η x)
    unfold uw1
    linarith
  · rw [uw_norm]
    exact h1
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun f => by positivity) iD (Eventually.of_forall fun f => ?_)).trans g
    show (f - c η) ^ 2 * ‖uw S s α β η f‖ ^ 2 ≤ dens ε (c η) (P η) _ _ _ _ f
    unfold uw
    rw [cx_sq, dens_sq]
    have := mul_le_mul_of_nonneg_right (W_ge (c η) f) (by positivity : 0 ≤ cb s 1 (cA ε S.E α β) S.χ η f ^ 2 + cb s 1 (cB ε S.E α β) S.χ η f ^ 2)
    nlinarith [sq_nonneg (ε * cb s 1 (cB ε S.E α β) S.χ1 η f - P η * cb s 1 (cA ε S.E α β) S.χ η f), sq_nonneg (ε * cb s 1 (cA ε S.E α β) S.χ1 η f + P η * cb s 1 (cB ε S.E α β) S.χ η f)]
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun f => by positivity) iD (Eventually.of_forall fun f => ?_)).trans g
    show ‖ε * uw1 S s α β η f - I * P η * uw S s α β η f‖ ^ 2 ≤ dens ε (c η) (P η) _ _ _ _ f
    unfold uw uw1
    rw [cx_D, dens_sq]
    have h0 : 0 ≤ W (c η) f := (sq_nonneg _).trans (W_ge (c η) f)
    have := mul_nonneg h0 (by positivity : 0 ≤ cb s 1 (cA ε S.E α β) S.χ η f ^ 2 + cb s 1 (cB ε S.E α β) S.χ η f ^ 2)
    linarith

end CFT.WavePacket
