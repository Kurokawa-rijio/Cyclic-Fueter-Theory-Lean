/-
  重ね合わせ Ψ₀ = ∫_{−π}^{π}ψ_ηdη での期待値（VI.8-B・C の道具）。

  Φ_η がほぼ β(η)ψ_η で、β が |η| > π/2 で 0 のとき、⟨Ψ₀, ∫Φ_ηdη⟩ は κ∫β(η)dη に近い（`expect`）。
  κ = ∫_{−π/2}^{π/2}Σ|c_i|²F(k, δ_i, s)ds は η によらない。k = R²/2ε。
-/
import CFT.Quantum.PacketFamily
import CFT.Foundations.OverlapWindow

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Coherent CFT.Superpose CFT.Overlap

variable {ε R : ℝ} {ι : Type}

/-- η の範囲（定義） -/
noncomputable def nu0 : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)

instance : IsFiniteMeasure nu0 := ⟨by unfold nu0; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

theorem nu0_univ : (nu0 univ).toReal = 2 * Real.pi := by
  unfold nu0
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- 重なりの関数（定義） -/
noncomputable def Kf (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, ((α i ^ 2 + β i ^ 2 : ℝ) : ℂ) * F (R ^ 2 / (2 * ε)) ((S.E i - R ^ 2) / (2 * ε)) t

/-- κ（定義） -/
noncomputable def kap (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : ℂ := ∫ t in (-(Real.pi / 2))..(Real.pi / 2), Kf R S s α β t

variable {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ}

theorem Kf_lap (h1 : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1) : Lap (R ^ 2 / (2 * ε)) (Kf R S s α β) := by
  refine ⟨continuous_finset_sum _ fun i _ => continuous_const.mul (F_cont _ _), fun t => ?_⟩
  unfold Kf
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ i ∈ s, ‖((α i ^ 2 + β i ^ 2 : ℝ) : ℂ) * F (R ^ 2 / (2 * ε)) ((S.E i - R ^ 2) / (2 * ε)) t‖
      = (α i ^ 2 + β i ^ 2) * Real.exp (-(R ^ 2 / (2 * ε) * (1 - Real.cos t))) := fun i _ => by
    rw [norm_mul, F_norm, norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h1

variable {A : ℝ}

/-- 定理（中）：⟨Ψ₀, ψ_η⟩ は重なりの関数の積分 -/
theorem inner_kf (hε : 0 < ε) (h : CF A (psi R S s α β)) (η : ℝ) :
    ∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q = ∫ η' in Ioc (-Real.pi) Real.pi, Kf R S s α β (η - η') := by
  have k := (inner_sup (ν := nu0) h.fam h.nn (h.fam.sec η) zero_le_one (fun q => by rw [one_mul]; exact h.b η q)).2
  have k2 := congrArg (starRingEnd ℂ) k
  rw [← integral_conj, ← integral_conj] at k2
  have e1 : ∀ q, (starRingEnd ℂ) ((starRingEnd ℂ) (psi R S s α β η q) * sup nu0 (psi R S s α β) q)
      = (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q := fun q => by rw [map_mul, conj_conj, mul_comm]
  simp only [e1] at k2
  rw [k2]
  unfold nu0
  refine integral_congr_ae (Eventually.of_forall fun η' => ?_)
  show (starRingEnd ℂ) (∫ q, (starRingEnd ℂ) (psi R S s α β η q) * psi R S s α β η' q) = _
  rw [← integral_conj]
  have e2 : ∀ q, (starRingEnd ℂ) ((starRingEnd ℂ) (psi R S s α β η q) * psi R S s α β η' q)
      = (starRingEnd ℂ) (psi R S s α β η' q) * psi R S s α β η q := fun q => by rw [map_mul, conj_conj, mul_comm]
  simp only [e2]
  exact psi_inner hε S s α β η η'

/-- 全体の大きさの評価の定数（定義） -/
noncomputable def Nk (ε R : ℝ) : ℝ := 3 * √(5 * Real.pi / (R ^ 2 / (2 * ε)))

/-- 定理（中・主）：‖Ψ₀‖² ≤ 2π·3√(5π/k) -/
theorem sup_norm (hε : 0 < ε) (hR : 0 < R) (h : CF A (psi R S s α β)) (h1 : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1) :
    ∫ q, ‖sup nu0 (psi R S s α β) q‖ ^ 2 ≤ Nk ε R * (2 * Real.pi) := by
  have hk : 0 < R ^ 2 / (2 * ε) := by positivity
  have k := (inner_sup (ν := nu0) h.fam h.nn (sup_meas (ν := nu0) h.fam) ENNReal.toReal_nonneg (sup_le h.fam)).2
  have e : ∀ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * sup nu0 (psi R S s α β) q = ((‖sup nu0 (psi R S s α β) q‖ ^ 2 : ℝ) : ℂ) := fun q => by
    rw [mul_comm, mul_conj, normSq_eq_abs, ← Complex.norm_eq_abs]
  have r : ∫ q, ((‖sup nu0 (psi R S s α β) q‖ ^ 2 : ℝ) : ℂ) = ((∫ q, ‖sup nu0 (psi R S s α β) q‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  simp only [e] at k
  rw [r] at k
  have b : ‖∫ η, (∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q) ∂nu0‖ ≤ Nk ε R * (nu0 univ).toReal := by
    refine norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurableSet_Ioc fun η hη => ?_)
    rw [inner_kf hε h]
    exact (Kf_lap h1).tot hk (abs_le.2 ⟨hη.1.le, hη.2⟩)
  rw [← k, norm_real, Real.norm_eq_abs, nu0_univ] at b
  exact (le_abs_self _).trans b

variable {Φ : ℝ → ℝ × ℝ → ℂ} {β' : ℝ → ℂ} {M D : ℝ}

/-- 定理（重・主）：期待値の評価 -/
theorem expect (hε : 0 < ε) (hR : 0 < R) (h : CF A (psi R S s α β)) (h' : Fam volume (fun q => A * ee q) Φ) (h1 : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1)
    (mβ : StronglyMeasurable β') (bβ : ∀ η, ‖β' η‖ ≤ M) (zβ : ∀ η, Real.pi / 2 < |η| → β' η = 0)
    (hD : ∀ η, |η| ≤ Real.pi → ∫ q, ‖Φ η q - β' η * psi R S s α β η q‖ ^ 2 ≤ D) :
    ‖(∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * sup nu0 Φ q) - kap R S s α β * ∫ η, β' η ∂nu0‖
      ≤ √D * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi) + M * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi) := by
  have hk : 0 ≤ R ^ 2 / (2 * ε) := by positivity
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bβ 0)
  have a1 := superpose (ν := nu0) h.fam h' h.nn mβ bβ (δ := √D)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun η hη => Real.sqrt_le_sqrt (hD η (abs_le.2 ⟨hη.1.le, hη.2⟩)))
  rw [nu0_univ] at a1
  have iβ : Integrable β' nu0 := Integrable.mono' (integrable_const M) mβ.aestronglyMeasurable (Eventually.of_forall bβ)
  obtain ⟨i2, -⟩ := inner_sup (ν := nu0) h.fam h.nn (sup_meas (ν := nu0) h.fam) ENNReal.toReal_nonneg (sup_le h.fam)
  have j2 : Integrable (fun η => ∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q) nu0 := i2.integral_prod_left
  have j3 : Integrable (fun η => β' η * ∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q) nu0 := j2.bdd_mul mβ.aestronglyMeasurable ⟨M, bβ⟩
  have a2 : ‖(∫ η, β' η * (∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q) ∂nu0) - kap R S s α β * ∫ η, β' η ∂nu0‖
      ≤ M * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (nu0 univ).toReal := by
    rw [← integral_mul_left, ← integral_sub j3 (iβ.const_mul _)]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun η => ?_)
    rcases lt_or_le (Real.pi / 2) |η| with hη | hη
    · rw [zβ η hη, zero_mul, mul_zero, sub_zero, norm_zero]
      positivity
    · rw [inner_kf hε h, show β' η * (∫ η' in Ioc (-Real.pi) Real.pi, Kf R S s α β (η - η')) - kap R S s α β * β' η
          = β' η * ((∫ η' in Ioc (-Real.pi) Real.pi, Kf R S s α β (η - η')) - kap R S s α β) by ring, norm_mul]
      refine mul_le_mul (bβ η) ?_ (norm_nonneg _) M0
      have w := (Kf_lap (R := R) (S := S) h1).win hk hη
      rwa [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at w
  rw [nu0_univ] at a2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ η, β' η * (∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * psi R S s α β η q) ∂nu0) _).trans (add_le_add ?_ a2)
  refine a1.trans ?_
  have := Real.sqrt_le_sqrt (sup_norm hε hR h h1)
  gcongr

end CFT.WavePacket
