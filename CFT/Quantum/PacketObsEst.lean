/-
  厳密な解での観測量の期待値（VI.8-C の道具）。

  Φ_η がほぼ β(η)ψ_η のとき |∫conjΨ·T − κ∫β| ≤ Co·(√√ε)³（`obs_est`）。T は Φ の重ね合わせに、小さい半直線の部分を足したもの。
-/
import CFT.Quantum.PacketObs
import CFT.Quantum.PacketRayGen

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Superpose

variable {ε R B M A Dc I0 : ℝ} {ι : Type} {c P : ℝ → ℝ}

theorem Nk_le (hε : 0 < ε) (hR : 0 < R) : Nk ε R * (2 * Real.pi) ≤ 126 / R * √ε := by
  set t := √ε
  have et : ε = t ^ 2 := (Real.sq_sqrt hε.le).symm
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have pp := Real.pi_pos
  have pi3 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  have a : √(5 * Real.pi / (R ^ 2 / (2 * ε))) ≤ 6 * t / R := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 5 * Real.pi / (R ^ 2 / (2 * ε)) = 10 * Real.pi * t ^ 2 / R ^ 2 := by rw [et]; field_simp; ring
    rw [this, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.pi_lt_d2, sq_nonneg t]
  unfold Nk
  calc 3 * √(5 * Real.pi / (R ^ 2 / (2 * ε))) * (2 * Real.pi) ≤ 3 * (6 * t / R) * 7 := by gcongr
    _ = 126 / R * t := by ring

theorem Nk_nn (ε R : ℝ) : 0 ≤ Nk ε R * (2 * Real.pi) := by unfold Nk; positivity

/-- 補題（中）：‖ψ_η‖ ≤ 1 -/
theorem psi_one (hε : 0 < ε) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ} (hs : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1) (η : ℝ) :
    ∫ q, ‖psi R S s α β η q‖ ^ 2 ≤ 1 := by
  obtain ⟨C, w1, h⟩ := Xw_loc (R := R) hε η
  have e : ∀ q : ℝ × ℝ, ‖psi R S s α β η q‖ ^ 2 = ‖Xw ε R η q.1‖ ^ 2 * ‖uw S s α β η q.2‖ ^ 2 := fun q => by unfold psi; rw [norm_mul, mul_pow]
  have v : ∫ q : ℝ × ℝ, ‖Xw ε R η q.1‖ ^ 2 * ‖uw S s α β η q.2‖ ^ 2 = (∫ x, ‖Xw ε R η x‖ ^ 2) * ∫ f, ‖uw S s α β η f‖ ^ 2 :=
    integral_prod_mul (fun x => ‖Xw ε R η x‖ ^ 2) fun f => ‖uw S s α β η f‖ ^ 2
  simp only [e]
  rw [v, uw_norm]
  exact mul_le_one₀ h.m0 (Finset.sum_nonneg fun i _ => by positivity) hs

/-- 定理（中）：重ね合わせの大きさ -/
theorem sup_sq {Φ : ℝ → ℝ × ℝ → ℂ} (h : Fam volume (fun q => A * ee q) Φ) {Q : ℝ} (hQ : ∀ η, |η| ≤ Real.pi → ∫ q, ‖Φ η q‖ ^ 2 ≤ Q) :
    Sq2 (sup nu0 Φ) ∧ ∫ q, ‖sup nu0 Φ q‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * Q := by
  have hi : Integrable (uncurry fun η q => ‖Φ η q‖ ^ 2) (nu0.prod volume) := by
    have b := (integrable_const (1 : ℝ) (μ := nu0)).prod_mul h.gi
    refine Integrable.mono' b (h.meas.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    obtain ⟨η, q⟩ := z
    simp only [uncurry_apply_pair, one_mul]
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.bd η q) 2
  have k := cs_fubini (ν := nu0) h.meas hi
    (fun q => (integrable_const (A * ee q)).mono' (h.secT q).norm.aestronglyMeasurable (Eventually.of_forall fun η => by rw [norm_norm]; exact h.bd η q))
    (fun q => (integrable_const ((A * ee q) ^ 2)).mono' ((h.secT q).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (h.bd η q) 2))
    (Q := Q) (ae_restrict_of_forall_mem measurableSet_Ioc fun η hη => hQ η (abs_le.2 ⟨hη.1.le, hη.2⟩))
  rw [nu0_univ] at k
  exact ⟨⟨sup_meas h, k.1⟩, k.2⟩

/-- 誤差の定数（定義） -/
noncomputable def Co (R Dc M I0 : ℝ) : ℝ := √Dc * √(126 / R) * 7 + 56 * M / R ^ 2 + (I0 + 4 / R ^ 4) + (49 * Dc + 49 * M ^ 2 + 63 / R)

/-- 補題（中）：Φ_η の大きさ -/
theorem phi_sq (hε : 0 < ε) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ} (hs : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1) (h : CF A (psi R S s α β))
    {Φ : ℝ → ℝ × ℝ → ℂ} (h' : Fam volume (fun q => A * ee q) Φ) {β' : ℝ → ℂ} {η : ℝ} (bβ : ‖β' η‖ ≤ M)
    (hD : ∫ q, ‖Φ η q - β' η * psi R S s α β η q‖ ^ 2 ≤ Dc * ε) : ∫ q, ‖Φ η q‖ ^ 2 ≤ 2 * (Dc * ε) + 2 * M ^ 2 := by
  have sψ := h.fam.sec η
  have sΦ := h'.sec η
  have iψ : Integrable fun q => ‖psi R S s α β η q‖ ^ 2 := (ee_sq A).mono' (sψ.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (h.b η q) 2)
  have iΦ : Integrable fun q => ‖Φ η q‖ ^ 2 := (ee_sq A).mono' (sΦ.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (h'.bd η q) 2)
  have t1 : ∀ q, ‖β' η * psi R S s α β η q‖ ^ 2 ≤ M ^ 2 * ‖psi R S s α β η q‖ ^ 2 := fun q => by
    rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bβ 2) (sq_nonneg _)
  have par : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have iD : Integrable fun q => ‖Φ η q - β' η * psi R S s α β η q‖ ^ 2 :=
    ((iΦ.const_mul 2).add (iψ.const_mul (2 * M ^ 2))).mono' ((sΦ.sub (stronglyMeasurable_const.mul sψ)).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]
      show _ ≤ 2 * ‖Φ η q‖ ^ 2 + 2 * M ^ 2 * ‖psi R S s α β η q‖ ^ 2
      linarith [par (Φ η q) (β' η * psi R S s α β η q), t1 q])
  have iB : Integrable fun q => 2 * ‖Φ η q - β' η * psi R S s α β η q‖ ^ 2 + 2 * M ^ 2 * ‖psi R S s α β η q‖ ^ 2 := (iD.const_mul 2).add (iψ.const_mul _)
  refine (integral_mono iΦ iB fun q => ?_).trans ?_
  · show ‖Φ η q‖ ^ 2 ≤ 2 * ‖Φ η q - β' η * psi R S s α β η q‖ ^ 2 + 2 * M ^ 2 * ‖psi R S s α β η q‖ ^ 2
    have := par (Φ η q - β' η * psi R S s α β η q) (-(β' η * psi R S s α β η q))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    linarith [t1 q]
  · rw [integral_add (iD.const_mul 2) (iψ.const_mul _), integral_mul_left, integral_mul_left]
    have := mul_le_mul_of_nonneg_left (psi_one (R := R) (S := S) hε hs η) (by positivity : 0 ≤ 2 * M ^ 2)
    linarith [hD]

/-- 補題（重）：誤差の大きさ -/
theorem co_num (hε : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < R) (M0 : 0 ≤ M) (D0 : 0 ≤ Dc) {IG IH NP N0 : ℝ} (hI : IG ≤ I0 * ε ^ 2) (I00 : 0 ≤ I0)
    (bG : IH ≤ 4 * Real.exp (-(R ^ 2 / ε))) (n1 : NP ≤ (2 * Real.pi) ^ 2 * (2 * (Dc * ε) + 2 * M ^ 2)) (n0 : N0 ≤ Nk ε R * (2 * Real.pi)) :
    1 / ε * (IG + IH) + ε / 2 * (NP + N0) + (√(Dc * ε) * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi) + M * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi))
      ≤ Co R Dc M I0 * √(√ε) ^ 3 := by
  set t := √ε with ht
  set u := √t with hu
  have t0' : 0 < t := Real.sqrt_pos.2 hε
  have u0 : 0 < u := Real.sqrt_pos.2 t0'
  have et : ε = t ^ 2 := (Real.sq_sqrt hε.le).symm
  have eu : t = u ^ 2 := (Real.sq_sqrt t0'.le).symm
  have u1 : u ≤ 1 := Real.sqrt_le_one.2 (Real.sqrt_le_one.2 h1)
  have e4 : ε = u ^ 4 := by rw [et, eu]; ring
  have u4 : ε ≤ u ^ 3 := by rw [e4]; exact pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have tle : t ≤ 1 := Real.sqrt_le_one.2 h1
  have nk := Nk_le hε hR
  have nk0 := Nk_nn ε R
  rw [← ht] at nk
  have pp := Real.pi_pos
  have pi3 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  have b1 : √(Dc * ε) * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi) ≤ √Dc * √(126 / R) * 7 * u ^ 3 := by
    have c1 : √(Dc * ε) = √Dc * u ^ 2 := by rw [Real.sqrt_mul D0, ← ht, eu]
    have c2 : √(Nk ε R * (2 * Real.pi)) ≤ √(126 / R) * u := by
      refine (Real.sqrt_le_sqrt nk).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity)]
    rw [c1]
    calc √Dc * u ^ 2 * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi) ≤ √Dc * u ^ 2 * (√(126 / R) * u) * 7 := by gcongr
      _ = _ := by ring
  have b2 : M * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi) ≤ 56 * M / R ^ 2 * u ^ 3 := by
    have k := (exp_inv (by positivity : 0 < R ^ 2 / (2 * ε))).1
    calc M * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi) ≤ M * (4 * (1 / (R ^ 2 / (2 * ε)))) * 7 := by
          have := Real.pi_le_four
          gcongr
      _ = 56 * M / R ^ 2 * ε := by field_simp; ring
      _ ≤ _ := by gcongr
  have b3 : 1 / ε * (IG + IH) ≤ (I0 + 4 / R ^ 4) * u ^ 3 := by
    have k := (exp_inv (by positivity : 0 < R ^ 2 / ε)).2
    calc 1 / ε * (IG + IH) ≤ 1 / ε * (I0 * ε ^ 2 + 4 * (1 / (R ^ 2 / ε) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hI (bG.trans ?_)) (by positivity)
          linarith
      _ = (I0 + 4 / R ^ 4) * ε := by field_simp; ring
      _ ≤ _ := by gcongr
  have b4 : ε / 2 * (NP + N0) ≤ (49 * Dc + 49 * M ^ 2 + 63 / R) * u ^ 3 := by
    have c1 : (2 * Real.pi) ^ 2 ≤ 49 := by nlinarith
    have c2 : 2 * (Dc * ε) + 2 * M ^ 2 ≤ 2 * Dc + 2 * M ^ 2 := by nlinarith
    have c3 : (2 * Real.pi) ^ 2 * (2 * (Dc * ε) + 2 * M ^ 2) ≤ 49 * (2 * Dc + 2 * M ^ 2) := mul_le_mul c1 c2 (by positivity) (by norm_num)
    have c4 : 126 / R * t ≤ 126 / R := mul_le_of_le_one_right (by positivity) tle
    calc ε / 2 * (NP + N0) ≤ ε / 2 * (49 * (2 * Dc + 2 * M ^ 2) + 126 / R) :=
          mul_le_mul_of_nonneg_left (add_le_add (n1.trans c3) (n0.trans (nk.trans c4))) (by positivity)
      _ = (49 * Dc + 49 * M ^ 2 + 63 / R) * ε := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add b3 b4) (add_le_add b1 b2)).trans (le_of_eq ?_)
  unfold Co
  ring

/-- 定理（重・主） -/
theorem obs_est (hε : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < R) (h2 : ε ≤ (R / 2) ^ 2) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ}
    (hs : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1) (h : CF A (psi R S s α β)) {Φ : ℝ → ℝ × ℝ → ℂ} (h' : Fam volume (fun q => A * ee q) Φ) {β' : ℝ → ℂ}
    (mβ : StronglyMeasurable β') (bβ : ∀ η, ‖β' η‖ ≤ M) (zβ : ∀ η, Real.pi / 2 < |η| → β' η = 0) (D0 : 0 ≤ Dc)
    (hD : ∀ η, |η| ≤ Real.pi → ∫ q, ‖Φ η q - β' η * psi R S s α β η q‖ ^ 2 ≤ Dc * ε) (zΦ : ∀ η (q : ℝ × ℝ), q.1 ≤ 0 → Φ η q = 0)
    {T Tr : ℝ × ℝ → ℂ} {G' : ℝ × ℝ → ℝ} (eT : ∀ q, T q = sup nu0 Φ q + Tr q) (mt : StronglyMeasurable Tr) (zr : ∀ q : ℝ × ℝ, q.1 ≤ 0 → Tr q = 0)
    (iG' : Integrable G') (g0' : ∀ q, 0 ≤ G' q) (hr' : ∀ q : ℝ × ℝ, 0 < q.1 → ‖Tr q‖ ^ 2 ≤ G' q) (hI : ∫ q, G' q ≤ I0 * ε ^ 2) (I00 : 0 ≤ I0) :
    Integrable (fun q => (starRingEnd ℂ) (psiT R S s α β q) * T q) ∧ ‖(∫ q, (starRingEnd ℂ) (psiT R S s α β q) * T q) - kap R S s α β * ∫ η, β' η ∂nu0‖ ≤ Co R Dc M I0 * √(√ε) ^ 3 := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bβ 0)
  have a1 := expect hε hR h h' hs mβ bβ zβ hD
  have nQ : ∀ η, |η| ≤ Real.pi → ∫ q, ‖Φ η q‖ ^ 2 ≤ 2 * (Dc * ε) + 2 * M ^ 2 := fun η hη => phi_sq hε hs h h' (bβ η) (hD η hη)
  obtain ⟨t0, n1⟩ := sup_sq h' nQ
  have n0 := sup_norm hε hR h hs
  have s0 : Sq2 (sup nu0 (psi R S s α β)) := (sup_sq h.fam fun η _ => psi_one hε hs η).1
  -- 半直線の部分
  obtain ⟨A1, h1'⟩ := psi_cf hε hR.le S s α β
  obtain ⟨iG, bG⟩ := psir_half hε hR h2 S s α β hs h1'
  have hr : ∀ q : ℝ × ℝ, 0 < q.1 → ‖psir R S s α β q‖ ^ 2 ≤ halfr R S s α β q := fun q hq => by
    unfold halfr
    rw [indicator_of_mem (show q.1 ∈ Ioi (0 : ℝ) from hq)]
  have z0 : ∀ q : ℝ × ℝ, q.1 ≤ 0 → sup nu0 Φ q = 0 := fun q hq => by
    unfold sup
    simp only [zΦ _ q hq, integral_zero]
  obtain ⟨iF, a2⟩ := obs_diff hε h1 (psiT_split S s α β) eT s0 t0 (psir_meas hε hR S s α β h1') mt z0 zr iG iG' (halfr_nn S s α β) g0' hr hr'
  -- 大きさ
  have tri := (norm_sub_le_norm_sub_add_norm_sub (∫ q, (starRingEnd ℂ) (psiT R S s α β q) * T q) (∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * sup nu0 Φ q)
    (kap R S s α β * ∫ η, β' η ∂nu0)).trans (add_le_add a2 a1)
  refine ⟨iF, tri.trans ?_⟩
  exact co_num hε h1 hR M0 D0 hI I00 bG n1 n0

end CFT.WavePacket
