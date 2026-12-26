/-
  厳密な解 Ψ の W_ε(b) と、軌道に沿った積分の差（VI.8-B の道具）。

  |W_ε(b)[Ψ] − κ∫_{−π/2}^{π/2}b̂(γ(η))dη| ≤ Er（`main_est`）。γ(η) = (R cos η, c(η); −R sin η, P(η))。
-/
import CFT.Quantum.PacketKappa

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology Function CFT.ModEnergy CFT.Overlap CFT.Superpose CFT.Semiclassical

variable {ε R B M L Y A : ℝ} {ι : Type} {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} {c P : ℝ → ℝ}

/-- 古典の軌道（定義）：c′ = −P、P′ = V′(c)/2、P² + V(c) = R²、大きさは B 以下 -/
structure Orb (R B : ℝ) (c P : ℝ → ℝ) : Prop where
  hc : ∀ η, HasDerivAt c (-P η) η
  hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η
  bc : ∀ η, |c η| ≤ B
  bP : ∀ η, |P η| ≤ B
  E : P 0 ^ 2 + V (c 0) = R ^ 2

/-- 記号の台（定義）：y ∈ Box Y、x ≥ x0 の外で 0 -/
structure Supp (Y x0 : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) : Prop where
  y : ∀ q y, y ∉ Box Y → b (q, y) = 0
  x : ∀ q y, q.1 < x0 → b (q, y) = 0
  x0 : 0 < x0

/-- 軌道の上の b̂（定義） -/
noncomputable def bo (R Y : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (c P : ℝ → ℝ) (η : ℝ) : ℂ := bh Y b (R * Real.cos η) (c η) (-(R * Real.sin η)) (P η)

/-- |η| ≤ π/2 に限ったもの（定義） -/
noncomputable def bo' (R Y : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (c P : ℝ → ℝ) : ℝ → ℂ := {η : ℝ | |η| ≤ Real.pi / 2}.indicator (bo R Y b c P)

theorem bh_le (hb : Sym M L b) (x0 f0 P1 P2 : ℝ) : ‖bh Y b x0 f0 P1 P2‖ ≤ M * mB Y := by
  unfold bh
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_eq_abs (cexp _), mul_comm I, abs_exp_ofReal_mul_I, mul_one]
  exact hb.bd _

theorem Orb.cont (h : Orb R B c P) : Continuous c ∧ Continuous P :=
  ⟨continuous_iff_continuousAt.2 fun η => (h.hc η).continuousAt, continuous_iff_continuousAt.2 fun η => (h.hP η).continuousAt⟩

theorem bo_meas (hb : Sym M L b) (h : Orb R B c P) : StronglyMeasurable (bo R Y b c P) := by
  obtain ⟨c1, c2⟩ := h.cont
  have cb := hb.c
  have hc : Continuous fun p : ℝ × (ℝ × ℝ) => b ((R * Real.cos p.1, c p.1), p.2) * cexp (I * (-(R * Real.sin p.1) * p.2.1 + P p.1 * p.2.2 : ℝ)) := by fun_prop
  exact hc.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Box Y))
    (f := fun (η : ℝ) (y : ℝ × ℝ) => b ((R * Real.cos η, c η), y) * cexp (I * (-(R * Real.sin η) * y.1 + P η * y.2 : ℝ)))

theorem hset : MeasurableSet {η : ℝ | |η| ≤ Real.pi / 2} := (isClosed_le _root_.continuous_abs continuous_const).measurableSet

theorem bo'_zero {η : ℝ} (hη : Real.pi / 2 < |η|) : bo' R Y b c P η = 0 := by
  unfold bo'
  exact indicator_of_not_mem (show η ∉ {η : ℝ | |η| ≤ Real.pi / 2} from not_le.2 hη) _

theorem bo'_le (hb : Sym M L b) (η : ℝ) : ‖bo' R Y b c P η‖ ≤ M * mB Y := by
  have M0 : 0 ≤ M * mB Y := (norm_nonneg _).trans (bh_le (Y := Y) hb 0 0 0 0)
  unfold bo'
  by_cases h : η ∈ {η : ℝ | |η| ≤ Real.pi / 2}
  · rw [indicator_of_mem h]; exact bh_le hb _ _ _ _
  · rw [indicator_of_not_mem h, norm_zero]; exact M0

/-- 補題（中）：|η| ≤ π では、制限しても変わらない -/
theorem bo'_eq {x0 : ℝ} (hs : Supp Y x0 b) (hR : 0 < R) {η : ℝ} (hη : |η| ≤ Real.pi) : bo' R Y b c P η = bo R Y b c P η := by
  unfold bo'
  by_cases h : η ∈ {η : ℝ | |η| ≤ Real.pi / 2}
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    have h' : Real.pi / 2 < |η| := not_le.1 h
    have hc : Real.cos η ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h'.le (by linarith [Real.pi_pos])
    have z : ∀ y, b ((R * Real.cos η, c η), y) = 0 := fun y => hs.x _ _ (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hR.le hc) hs.x0)
    unfold bo bh
    simp only [z, zero_mul, integral_zero]

theorem CF.mono {A A' : ℝ} {ψ : ℝ → ℝ × ℝ → ℂ} (h : CF A ψ) (hA : A ≤ A') : CF A' ψ :=
  ⟨h.A0.trans hA, h.c, fun η q => (h.b η q).trans (mul_le_mul_of_nonneg_right hA (ee_pos q).le)⟩

/-- u の側の定数（定義） -/
noncomputable def Ku (B : ℝ) : ℝ := K0c B * Real.exp ((4 * B + 3) * Real.pi)

theorem Ku_nn (B : ℝ) : 0 ≤ Ku B := by unfold Ku K0c; positivity

/-- 誤差（定義） -/
noncomputable def Er (M L Y R B ε : ℝ) : ℝ :=
  M * mB Y * (2 / ε * (4 * Real.exp (-(R ^ 2 / ε))) + ε * (Nk ε R * (2 * Real.pi)))
    + (√(mB Y ^ 2 * (Qc M L Y 4 (Ku B) * ε)) * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi) + M * mB Y * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi))

/-- 定理（重・主） -/
theorem main_est (hε : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < R) (h2 : ε ≤ (R / 2) ^ 2) (ho : Orb R B c P) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ}
    (g : Good ε B (c 0) (P 0) S s α β) (hb : Sym M L b) {x0 : ℝ} (hs : Supp Y x0 b) (hY : ε / 2 * Y < x0) :
    ‖wig volume (ε / 2) (psiT R S s α β) b - kap R S s α β * ∫ η, bo' R Y b c P η ∂nu0‖ ≤ Er M L Y R B ε := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
  have m0 : 0 ≤ mB Y := ENNReal.toReal_nonneg
  obtain ⟨A0, h0⟩ := psi_cf hε hR.le S s α β
  have f0 := op_fam (Y := Y) hb h0 hε
  set A2 := mB Y * M * A0 * Real.exp (ε * (2 * Y))
  have A2p : 0 ≤ A2 := by have := h0.A0; positivity
  have h : CF (A0 + A2) (psi R S s α β) := h0.mono (by linarith)
  have h' : Fam volume (fun q => (A0 + A2) * ee q) fun η => opT ε Y b (psi R S s α β η) :=
    ⟨f0.meas, fun η q => (f0.bd η q).trans (mul_le_mul_of_nonneg_right (by linarith [h0.A0]) (ee_pos q).le), ee_sq _⟩
  -- 作用素の評価
  obtain ⟨Cu, lu⟩ := uw_loc S s α β hε ho.hc ho.hP ho.bc ho.bP g.le1 g.en
  have hD : ∀ η, |η| ≤ Real.pi → ∫ q, ‖opT ε Y b (psi R S s α β η) q - bo' R Y b c P η * psi R S s α β η q‖ ^ 2 ≤ mB Y ^ 2 * (Qc M L Y 4 (Ku B) * ε) := fun η hη => by
    obtain ⟨Cx, w1, lx⟩ := Xw_loc (R := R) hε η
    rw [bo'_eq hs hR hη]
    exact op_bound hb hε h1 lx (lu η hη) (by norm_num) (Ku_nn B)
  have mβ : StronglyMeasurable (bo' R Y b c P) := (bo_meas hb ho).indicator hset
  have ex := expect hε hR h h' g.le1 mβ (bo'_le hb) (fun η hη => bo'_zero hη) hD
  -- W(Ψ₀)
  have sm := sup_meas (ν := nu0) h.fam
  have sb : ∀ q, ‖sup nu0 (psi R S s α β) q‖ ≤ (2 * Real.pi * (A0 + A2)) * ee q := fun q => by
    have := sup_le (ν := nu0) h.fam q
    rw [nu0_univ] at this
    linarith
  have sA : 0 ≤ 2 * Real.pi * (A0 + A2) := mul_nonneg (by positivity) h.A0
  have e0 : wig volume (ε / 2) (sup nu0 (psi R S s α β)) b = ∫ q, (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * sup nu0 (fun η => opT ε Y b (psi R S s α β η)) q := by
    rw [wig_eq hb hs.y sm sb sA hε]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show (starRingEnd ℂ) (sup nu0 (psi R S s α β) q) * opT ε Y b (sup nu0 (psi R S s α β)) q = _
    rw [op_sup hb h hε]
  rw [← e0] at ex
  -- 半直線の部分
  obtain ⟨iG, bG⟩ := psir_half hε hR h2 S s α β g.le1 h
  have hr : ∀ q : ℝ × ℝ, 0 < q.1 → ‖psir R S s α β q‖ ^ 2 ≤ halfr R S s α β q := fun q hq => by
    unfold halfr
    rw [indicator_of_mem (show q.1 ∈ Ioi (0 : ℝ) from hq)]
  have df := wig_diff hb hs.y hs.x hε h1 hY (psiT_split S s α β) sm (psir_meas hε hR S s α β h) sb sA (halfr_meas hε hR S s α β h) iG (halfr_nn S s α β) hr
  have nn := sup_norm hε hR h g.le1
  have df2 : M * mB Y * (2 / ε * (∫ q, halfr R S s α β q) + ε * ∫ q, ‖sup nu0 (psi R S s α β) q‖ ^ 2)
      ≤ M * mB Y * (2 / ε * (4 * Real.exp (-(R ^ 2 / ε))) + ε * (Nk ε R * (2 * Real.pi))) := by gcongr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (wig volume (ε / 2) (sup nu0 (psi R S s α β)) b) _).trans (add_le_add (df.trans df2) ex)

end CFT.WavePacket
