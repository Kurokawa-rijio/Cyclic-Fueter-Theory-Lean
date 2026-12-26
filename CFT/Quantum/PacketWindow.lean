/-
  厳密な解の、位置の密度と Klein–Gordon の流れ（VI.8-C の道具）。

  位置の関数 m（有界、Lipschitz 連続、x ≤ 0 で 0）について、κ で割る前の評価：
  （1）∫m|Ψ|² ≈ κ∫m(γ(η))dη（`dens_win`）
  （2）∫conjΨ·m(−iε∂_xΨ) ≈ κ∫m(γ(η))·(−R sin η)dη（`cur_win`）
-/
import CFT.Quantum.PacketObsEst

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Superpose

variable {ε R B M L : ℝ} {ι : Type} {c P : ℝ → ℝ} {m : ℝ × ℝ → ℝ}

/-- 軌道の上の m（|η| ≤ π/2 に限る、重み a つき）（定義） -/
noncomputable def mo (R : ℝ) (m : ℝ × ℝ → ℝ) (c a : ℝ → ℝ) : ℝ → ℂ := {η : ℝ | |η| ≤ Real.pi / 2}.indicator fun η => ((m (R * Real.cos η, c η) * a η : ℝ) : ℂ)

theorem mo_meas (hm : Pos M L m) (hc : Continuous c) {a : ℝ → ℝ} (ha : Continuous a) : StronglyMeasurable (mo R m c a) := by
  have := hm.c
  exact (by fun_prop : Continuous fun η => ((m (R * Real.cos η, c η) * a η : ℝ) : ℂ)).stronglyMeasurable.indicator hset

theorem mo_le (hm : Pos M L m) {a : ℝ → ℝ} {A : ℝ} (ha : ∀ η, |a η| ≤ A) (η : ℝ) : ‖mo R m c a η‖ ≤ M * A := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hm.bd 0)
  have A0 : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  unfold mo
  by_cases h : η ∈ {η : ℝ | |η| ≤ Real.pi / 2}
  · rw [indicator_of_mem h, norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm.bd _) (ha η) (abs_nonneg _) M0
  · rw [indicator_of_not_mem h, norm_zero]; positivity

theorem mo_zero {a : ℝ → ℝ} {η : ℝ} (hη : Real.pi / 2 < |η|) : mo R m c a η = 0 :=
  indicator_of_not_mem (show η ∉ {η : ℝ | |η| ≤ Real.pi / 2} from not_le.2 hη) _

theorem mo_eq (z : ∀ q : ℝ × ℝ, q.1 ≤ 0 → m q = 0) (hR : 0 < R) {a : ℝ → ℝ} {η : ℝ} (hη : |η| ≤ Real.pi) :
    mo R m c a η = ((m (R * Real.cos η, c η) * a η : ℝ) : ℂ) := by
  unfold mo
  by_cases h : η ∈ {η : ℝ | |η| ≤ Real.pi / 2}
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    have h' : Real.pi / 2 < |η| := not_le.1 h
    have hc : Real.cos η ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h'.le (by linarith [Real.pi_pos])
    rw [z _ (mul_nonpos_of_nonneg_of_nonpos hR.le hc), zero_mul, ofReal_zero]

/-- 補題（軽）：m を掛けた族 -/
theorem m_fam (hm : Pos M L m) {A : ℝ} {ψ : ℝ → ℝ × ℝ → ℂ} (h : CF A ψ) (z : ℂ) : Fam volume (fun q => ‖z‖ * M * A * ee q) fun η q => (m q : ℂ) * (z * ψ η q) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hm.bd 0)
  refine ⟨?_, fun η q => ?_, ee_sq _⟩
  · exact ((continuous_ofReal.comp (hm.c.comp continuous_snd)).mul (continuous_const.mul h.c)).stronglyMeasurable
  · rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    have := mul_le_mul (hm.bd q) (mul_le_mul_of_nonneg_left (h.b η q) (norm_nonneg z)) (by positivity) M0
    linarith

theorem m_sup (ψ : ℝ → ℝ × ℝ → ℂ) (z : ℂ) (q : ℝ × ℝ) : sup nu0 (fun η q => (m q : ℂ) * (z * ψ η q)) q = (m q : ℂ) * (z * sup nu0 ψ q) := by
  unfold sup
  rw [integral_mul_left, integral_mul_left]

theorem Fam.mono {g g' : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ × ℝ → ℂ} (h : Fam volume g ψ) (hg : ∀ q, g q ≤ g' q) (i : Integrable fun q => g' q ^ 2) : Fam volume g' ψ :=
  ⟨h.meas, fun η q => (h.bd η q).trans (hg q), i⟩

/-- 密度の定数（定義） -/
noncomputable def Dd1 (L B : ℝ) : ℝ := 2 * L ^ 2 * (4 + Ku B)

/-- 定理（重・主）：密度 -/
theorem dens_win (hε : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < R) (h2 : ε ≤ (R / 2) ^ 2) (ho : Orb R B c P) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ}
    (g : Good ε B (c 0) (P 0) S s α β) (hm : Pos M L m) (z : ∀ q : ℝ × ℝ, q.1 ≤ 0 → m q = 0) :
    Integrable (fun q => (starRingEnd ℂ) (psiT R S s α β q) * ((m q : ℂ) * psiT R S s α β q)) ∧ ‖(∫ q, (starRingEnd ℂ) (psiT R S s α β q) * ((m q : ℂ) * psiT R S s α β q)) - kap R S s α β * ∫ η, mo R m c (fun _ => 1) η ∂nu0‖
      ≤ Co R (Dd1 L B) (M * 1) (4 * M ^ 2 / R ^ 4) * √(√ε) ^ 3 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hm.bd 0)
  obtain ⟨A, h⟩ := psi_cf hε hR.le S s α β
  have f := m_fam hm h 1
  have A0 := h.A0
  set A' := A + ‖(1 : ℂ)‖ * M * A
  have hA' : A ≤ A' := le_add_of_nonneg_right (by positivity)
  have h' : CF A' (psi R S s α β) := h.mono hA'
  have f' := Fam.mono f (g' := fun q => A' * ee q) (fun q => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A0) (ee_pos q).le) (ee_sq _)
  obtain ⟨Cu, lu⟩ := uw_loc S s α β hε ho.hc ho.hP ho.bc ho.bP g.le1 g.en
  have K0 := Ku_nn B
  obtain ⟨iG, bG⟩ := psir_half hε hR h2 S s α β g.le1 h
  refine obs_est hε h1 hR h2 g.le1 h' f' (mo_meas hm ho.cont.1 continuous_const) (mo_le hm (A := 1) fun _ => by rw [abs_one]) (fun η hη => mo_zero hη)
    (by unfold Dd1; positivity) (fun η hη => ?_) (fun η q hq => by simp only [z q hq, ofReal_zero, zero_mul])
    (Tr := fun q => (m q : ℂ) * psir R S s α β q) (G' := fun q => M ^ 2 * halfr R S s α β q)
    (fun q => by rw [m_sup, psiT_split]; ring) ((continuous_ofReal.comp hm.c).stronglyMeasurable.mul (psir_meas hε hR S s α β h))
    (fun q hq => by simp only [z q hq, ofReal_zero, zero_mul]) (iG.const_mul _) (fun q => mul_nonneg (sq_nonneg _) (halfr_nn S s α β q)) (fun q hq => ?_) ?_ (by positivity)
  · obtain ⟨Cx, w1, lx⟩ := Xw_loc (R := R) hε η
    have k := mult_est hm lx (lu η hη)
    rw [mo_eq z hR hη]
    simp only [mul_one, one_mul]
    exact k
  · have e : halfr R S s α β q = ‖psir R S s α β q‖ ^ 2 := by
      unfold halfr
      rw [indicator_of_mem (show q.1 ∈ Ioi (0 : ℝ) from hq)]
    show ‖(m q : ℂ) * psir R S s α β q‖ ^ 2 ≤ M ^ 2 * halfr R S s α β q
    rw [e, norm_mul, mul_pow, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm.bd q) 2) (sq_nonneg _)
  · rw [integral_mul_left]
    have k := (exp_inv (by positivity : 0 < R ^ 2 / ε)).2
    calc M ^ 2 * ∫ q, halfr R S s α β q ≤ M ^ 2 * (4 * (1 / (R ^ 2 / ε) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (bG.trans ?_) (sq_nonneg _)
          linarith
      _ = _ := by field_simp; ring

/-- 流れの定数（定義） -/
noncomputable def Dd2 (R M L B : ℝ) : ℝ := 2 * M ^ 2 * 4 + 4 * R ^ 2 * L ^ 2 * (4 + Ku B)

/-- 定理（重・主）：Klein–Gordon の流れ -/
theorem cur_win (hε : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < R) (h2 : 2 * ε ≤ (R / 2) ^ 2) (ho : Orb R B c P) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ}
    (g : Good ε B (c 0) (P 0) S s α β) (hm : Pos M L m) (z : ∀ q : ℝ × ℝ, q.1 ≤ 0 → m q = 0) :
    Integrable (fun q => (starRingEnd ℂ) (psiT R S s α β q) * ((m q : ℂ) * (-I * ε * psiTx R S s α β q))) ∧ ‖(∫ q, (starRingEnd ℂ) (psiT R S s α β q) * ((m q : ℂ) * (-I * ε * psiTx R S s α β q))) - kap R S s α β * ∫ η, mo R m c (fun η => -(R * Real.sin η)) η ∂nu0‖
      ≤ Co R (Dd2 R M L B) (M * R) (128 * M ^ 2 / R ^ 2) * √(√ε) ^ 3 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hm.bd 0)
  have h2' : ε ≤ (R / 2) ^ 2 := by linarith
  obtain ⟨A, h⟩ := psi_cf hε hR.le S s α β
  obtain ⟨A1, h3⟩ := psi1_cf hε hR.le S s α β
  have f := m_fam hm h3 (-I * ε)
  have A0 := h.A0
  have A10 := h3.A0
  set A' := A + ‖-I * (ε : ℂ)‖ * M * A1
  have hA' : A ≤ A' := le_add_of_nonneg_right (by positivity)
  have h' : CF A' (psi R S s α β) := h.mono hA'
  have f' := Fam.mono f (g' := fun q => A' * ee q) (fun q => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A0) (ee_pos q).le) (ee_sq _)
  obtain ⟨Cu, lu⟩ := uw_loc S s α β hε ho.hc ho.hP ho.bc ho.bP g.le1 g.en
  have K0 := Ku_nn B
  obtain ⟨iG, bG⟩ := psirx_half hε hR h2 S s α β g.le1 h3
  refine obs_est hε h1 hR h2' g.le1 h' f' (mo_meas hm ho.cont.1 (by fun_prop)) (mo_le hm (A := R) fun η => ?_) (fun η hη => mo_zero hη)
    (by unfold Dd2; positivity) (fun η hη => ?_) (fun η q hq => by simp only [z q hq, ofReal_zero, zero_mul])
    (Tr := fun q => (m q : ℂ) * (-I * ε * psirx R S s α β q)) (G' := fun q => M ^ 2 * halfg (fun q => (ε : ℂ) * psirx R S s α β q) q)
    (fun q => by rw [m_sup, psiTx_split]; ring) ((continuous_ofReal.comp hm.c).stronglyMeasurable.mul (stronglyMeasurable_const.mul (psirx_meas hε hR S s α β h3)))
    (fun q hq => by simp only [z q hq, ofReal_zero, zero_mul]) (iG.const_mul _) (fun q => mul_nonneg (sq_nonneg _) (halfg_nn _ q)) (fun q hq => ?_) ?_ (by positivity)
  · rw [abs_neg, abs_mul, _root_.abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_sin_le_one η)
  · obtain ⟨Cx, lx⟩ := Xw1_loc (R := R) hε η
    have k := cur_est hm lx (lu η hη) (by positivity)
    rw [mo_eq z hR hη]
    have e : ∀ q : ℝ × ℝ, (m q : ℂ) * (-I * ε * psi1 R S s α β η q) = (m q : ℂ) * (-I * ε * Xw1 ε R η q.1 * uw S s α β η q.2) := fun q => by unfold psi1; ring
    simp only [e]
    refine k.trans ?_
    have s2 : (-(R * Real.sin η)) ^ 2 ≤ R ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq η, sq_nonneg (R * Real.cos η)]
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    have := mul_le_mul_of_nonneg_right s2 (by positivity : 0 ≤ 4 * L ^ 2 * (4 + Ku B))
    unfold Dd2
    show 2 * M ^ 2 * 4 + 4 * (-(R * Real.sin η)) ^ 2 * L ^ 2 * (4 + Ku B) ≤ _
    linarith
  · show ‖(m q : ℂ) * (-I * ε * psirx R S s α β q)‖ ^ 2 ≤ M ^ 2 * halfg (fun q => (ε : ℂ) * psirx R S s α β q) q
    rw [halfg_eq _ hq, norm_mul, mul_pow, norm_real, Real.norm_eq_abs]
    have : ‖-I * ε * psirx R S s α β q‖ = ‖(ε : ℂ) * psirx R S s α β q‖ := by rw [mul_assoc, norm_mul, norm_neg, norm_I, one_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm.bd q) 2) (sq_nonneg _)
  · rw [integral_mul_left]
    have k := (exp_inv (by positivity : 0 < R ^ 2 / (4 * ε))).1
    calc M ^ 2 * ∫ q, halfg (fun q => (ε : ℂ) * psirx R S s α β q) q ≤ M ^ 2 * (32 * ε * (1 / (R ^ 2 / (4 * ε)))) := by
          refine mul_le_mul_of_nonneg_left (bG.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by field_simp; ring

end CFT.WavePacket
