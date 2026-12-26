/-
  厳密な解の x 微分と、その二つの部分（VI.8-C の道具）。

  ∂_xΨ = ∫_{−π}^{π}∂_xψ_ηdη + ∂_xΨ_r（`psiTx_split`）。X_η′ = N∂_xa（`Xw1`）も共通の e^{−|x|} の評価をもつ（`psi1_cf`）。
-/
import CFT.Quantum.PacketMult

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Coherent CFT.Superpose

variable {ε R : ℝ} {ι : Type}

/-- X_η の x 微分（定義） -/
noncomputable def Xw1 (ε R η x : ℝ) : ℂ := Nx ε R * ck1 ε (zc (R / 2) η) x

theorem Xw1_d (hε : ε ≠ 0) (η x : ℝ) : HasDerivAt (Xw ε R η) (Xw1 ε R η x) x := (ck_deriv hε (zc (R / 2) η) x).const_mul _

/-- 補題（中）：微分を `Xw1` と書いた `Loc` -/
theorem Xw1_loc (hε : 0 < ε) (η : ℝ) : ∃ C, Loc C ε 4 (R * Real.cos η) (-(R * Real.sin η)) (Xw ε R η) (Xw1 ε R η) := by
  obtain ⟨C, w1, h⟩ := Xw_loc (R := R) hε η
  have e : w1 = Xw1 ε R η := funext fun x => (h.d x).unique (Xw1_d hε.ne' η x)
  rw [e] at h
  exact ⟨C, h⟩

/-- 補題（中）：e^{−2|x|} の評価 -/
theorem Xw_le2 (hε : 0 < ε) (hR : 0 ≤ R) (η x : ℝ) : ‖Xw ε R η x‖ ≤ 2 * (gN ε * Real.exp (2 * ε + 2 * R)) * Real.exp (-|x|) ^ 2 := by
  rw [Xw_eq hε.ne', norm_mul, ps_norm, one_mul]
  have hn := (gN_pos hε).le
  set c := R * Real.cos η
  have hc : |c| ≤ R := by rw [abs_mul, _root_.abs_of_nonneg hR]; exact mul_le_of_le_one_right hR (Real.abs_cos_le_one η)
  have hE : 0 ≤ gE ε (x - c) := (Real.exp_pos _).le
  have k2 : gE ε (x - c) ≤ Real.exp (2 * ε + 2 * R) * Real.exp (-|x|) ^ 2 :=
    (gE_le c hε x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity))
  have t : ∀ t : ℝ, |t| ≤ 1 → |gN ε * (gE ε (x - c) * t)| ≤ gN ε * (Real.exp (2 * ε + 2 * R) * Real.exp (-|x|) ^ 2) := fun t ht => by
    rw [abs_mul, abs_mul, _root_.abs_of_nonneg hn, _root_.abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hE ht).trans k2) hn
  have := cx_le (a := ga ε c (-(R * Real.sin η))) (b := gb ε c (-(R * Real.sin η))) (x := x) (t _ (Real.abs_cos_le_one _)) (t _ (Real.abs_sin_le_one _))
  unfold gw
  linarith

theorem zc_norm (hR : 0 ≤ R) (η : ℝ) : ‖zc (R / 2) η‖ = R / 2 := by
  unfold zc
  rw [norm_mul, norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity), ← neg_mul, ← ofReal_neg, Complex.norm_eq_abs, abs_exp_ofReal_mul_I, mul_one]

theorem Xw1_le (hε : 0 < ε) (hR : 0 ≤ R) (η x : ℝ) : ‖Xw1 ε R η x‖ ≤ (1 + R) / ε * (2 * (gN ε * Real.exp (2 * ε + 2 * R))) * Real.exp (-|x|) := by
  have e : Xw1 ε R η x = (2 * zc (R / 2) η - x) / ε * Xw ε R η x := by unfold Xw1 Xw ck1; ring
  have n : ‖(2 * zc (R / 2) η - x) / (ε : ℂ)‖ ≤ (R + |x|) / ε := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hε.le]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) hε.le
    rw [norm_mul, zc_norm hR, norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  have G0 := (gN_pos hε).le
  have E0 := Real.exp_pos (-|x|)
  have q : (R + |x|) * Real.exp (-|x|) ≤ 1 + R := by
    have a := Real.add_one_le_exp |x|
    have b : Real.exp |x| * Real.exp (-|x|) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have c : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg x])
    nlinarith
  rw [e, norm_mul]
  refine (mul_le_mul n (Xw_le2 hε hR η x) (norm_nonneg _) (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 1 / ε * (2 * (gN ε * Real.exp (2 * ε + 2 * R))) * Real.exp (-|x|))
  calc (R + |x|) / ε * (2 * (gN ε * Real.exp (2 * ε + 2 * R)) * Real.exp (-|x|) ^ 2)
      = (R + |x|) * Real.exp (-|x|) * (1 / ε * (2 * (gN ε * Real.exp (2 * ε + 2 * R))) * Real.exp (-|x|)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- 微分の族（定義） -/
noncomputable def psi1 (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (η : ℝ) (q : ℝ × ℝ) : ℂ := Xw1 ε R η q.1 * uw S s α β η q.2

section cont
attribute [local irreducible] ck zc

theorem Xw1_cont2 (ε R : ℝ) : Continuous fun p : ℝ × ℝ => Xw1 ε R p.2 p.1 := by
  show Continuous fun p : ℝ × ℝ => (Nx ε R : ℂ) * ((2 * zc (R / 2) p.2 - (p.1 : ℂ)) / (ε : ℂ) * ck ε (zc (R / 2) p.2) p.1)
  exact continuous_const.mul ((lin_cont ε (R / 2)).mul (hk_cont ε (R / 2)))

end cont

section cf
attribute [local irreducible] Xw1 uw

theorem psi1_cont (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : Continuous (uncurry (psi1 R S s α β)) := by
  show Continuous fun p : ℝ × (ℝ × ℝ) => Xw1 ε R p.1 p.2.1 * uw S s α β p.1 p.2.2
  have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => Xw1 ε R p.1 p.2.1 := (Xw1_cont2 ε R).comp ((continuous_fst.comp continuous_snd).prod_mk continuous_fst)
  have h2 : Continuous fun p : ℝ × (ℝ × ℝ) => uw S s α β p.1 p.2.2 := (uw_cont2 S s α β).comp ((continuous_snd.comp continuous_snd).prod_mk continuous_fst)
  exact h1.mul h2

end cf

/-- 定理（中）：微分の族も連続で一様に押さえられている -/
theorem psi1_cf (hε : 0 < ε) (hR : 0 ≤ R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : ∃ A, CF A (psi1 R S s α β) := by
  have hs := finite_small s S.E α β S.χ S.χ1 (ε := ε) S.D0 (fun i _ => S.b0 i) (fun i _ => S.b1 i)
  set C := ∑ i ∈ s, (1 + |S.E i|) * (|α i| + |β i|) * S.D i
  have C0 : 0 ≤ C := hs.C0
  have G0 := (gN_pos hε).le
  refine ⟨(1 + R) / ε * (2 * (gN ε * Real.exp (2 * ε + 2 * R))) * (2 * C), by positivity, psi1_cont S s α β, fun η q => ?_⟩
  unfold psi1 ee
  rw [norm_mul]
  have b1 := Xw1_le hε hR η q.1
  have b2 : ‖uw S s α β η q.2‖ ≤ 2 * C * Real.exp (-|q.2|) := by
    have := cx_le (hs.a η q.2) (hs.b η q.2)
    unfold uw
    linarith
  have := mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
  linarith

section cont'
attribute [local irreducible] ck1 zc ph

theorem ck1ph_cont (ε r ν x : ℝ) : Continuous fun η : ℝ => ck1 ε (zc r η) x * ph ν η :=
  (cont1 ε r ν).comp (continuous_const.prod_mk continuous_id : Continuous fun η : ℝ => (x, η))

end cont'

/-- ∂_xΨ（定義） -/
noncomputable def psiTx (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : ℂ :=
  Nx ε R * ∑ i ∈ s, ci' α β i * ph1 ε (R / 2) (nu ε S.E i) q.1 * S.χ i q.2

/-- 半直線の部分の x 微分（定義） -/
noncomputable def psirx (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : ℂ :=
  ∑ i ∈ s, (Nx ε R * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra1 ε (R / 2) (nu ε S.E i) q.1) * S.χ i q.2

theorem psiT_dx (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (x f : ℝ) :
    HasDerivAt (fun x => psiT R S s α β (x, f)) (psiTx R S s α β (x, f)) x :=
  (HasDerivAt.sum fun i _ => ((ph0_deriv hε (by positivity) x).const_mul (ci' α β i)).mul_const (S.χ i f : ℂ)).const_mul _

/-- 定理（中・主） -/
theorem psiTx_split (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) :
    psiTx R S s α β q = sup nu0 (psi1 R S s α β) q + psirx R S s α β q := by
  have e0 : sup nu0 (psi1 R S s α β) q = ∑ i ∈ s, Nx ε R * ci' α β i * ci1 ε (R / 2) (nu ε S.E i) q.1 * S.χ i q.2 := by
    have e1 : ∀ η, psi1 R S s α β η q = ∑ i ∈ s, (Nx ε R * ci' α β i * S.χ i q.2) * (ck1 ε (zc (R / 2) η) q.1 * ph (nu ε S.E i) η) := fun η => by
      unfold psi1 Xw1
      rw [uw_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold gm ci' ph
      push_cast
      ring
    have ii : ∀ i ∈ s, Integrable (fun η => (Nx ε R * ci' α β i * S.χ i q.2) * (ck1 ε (zc (R / 2) η) q.1 * ph (nu ε S.E i) η)) nu0 := fun i _ => by
      exact (continuous_const.mul (ck1ph_cont ε (R / 2) (nu ε S.E i) q.1)).integrableOn_Ioc
    unfold sup
    rw [integral_congr_ae (Eventually.of_forall e1), integral_finset_sum _ ii]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_left]
    unfold ci1 nu0
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    ring
  rw [e0]
  unfold psiTx psirx ph1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end CFT.WavePacket
