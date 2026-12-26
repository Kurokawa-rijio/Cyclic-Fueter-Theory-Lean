/-
  位置の密度と Klein–Gordon の流れの、半古典極限（VI.8-C の道具）。

  （1）∫m|Ψ_ε|² → ∫_{−π/2}^{π/2}m(γ(η))dη（`dens_limit`）
  （2）∫m·Im(conjΨ_ε·ε∂_xΨ_ε) → ∫_{−π/2}^{π/2}m(γ(η))·(−R sin η)dη（`cur_limit`）
-/
import CFT.Quantum.PacketWindow

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy CFT.Superpose

variable {ε R B M L : ℝ} {ι : Type} {c P : ℝ → ℝ} {m : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℂ}

/-- 補題（中）：κ で割ったあとの評価 -/
theorem div_kap (hε : 0 < ε) (hR : 0 < R) (he : ε ≤ e1 R B) (ho : Orb R B c P) {S : Eig ε ι} {s : Finset ι} {α β : ι → ℝ} (g : Good ε B (c 0) (P 0) S s α β)
    {X Z : ℂ} {C : ℝ} (h : ‖X - kap R S s α β * Z‖ ≤ C * √(√ε) ^ 3) :
    0 < (kap R S s α β).re ∧ ‖((1 / (kap R S s α β).re : ℝ) : ℂ) * X - Z‖ ≤ C / k0 R B * √(√ε) := by
  obtain ⟨-, -, h3⟩ := e1_use hR he
  have k := kap_lower hε hR ho.E g h3
  have k0p : 0 < k0 R B := by unfold k0; positivity
  have t0 : 0 < √ε := Real.sqrt_pos.2 hε
  rw [kap_real] at h
  set κ := (kap R S s α β).re
  have κ0 : 0 < κ := lt_of_lt_of_le (by positivity) k
  refine ⟨κ0, ?_⟩
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr κ0.ne'
  have e : ((1 / κ : ℝ) : ℂ) * X - Z = ((1 / κ : ℝ) : ℂ) * (X - (κ : ℂ) * Z) := by
    rw [mul_sub, ← mul_assoc]
    push_cast
    rw [one_div_mul_cancel hκ', one_mul]
  rw [e, norm_mul, norm_real, Real.norm_eq_abs, _root_.abs_of_pos (by positivity : 0 < 1 / κ)]
  set u := √(√ε)
  have u2 : √ε = u ^ 2 := (Real.sq_sqrt t0.le).symm
  have u0 : 0 < u := Real.sqrt_pos.2 t0
  have C0 : 0 ≤ C * u ^ 3 := (norm_nonneg _).trans h
  rw [u2] at k
  calc 1 / κ * _ ≤ 1 / (k0 R B * u ^ 2) * (C * u ^ 3) := mul_le_mul (one_div_le_one_div_of_le (by positivity) k) h (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- 補題（中）：|η| ≤ π/2 の積分 -/
theorem mo_int (a : ℝ → ℝ) : ∫ η, mo R m c a η ∂nu0 = ((∫ η in (-(Real.pi / 2))..(Real.pi / 2), m (R * Real.cos η, c η) * a η : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have sub : {η : ℝ | |η| ≤ Real.pi / 2} ∩ Ioc (-Real.pi) Real.pi = Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    ext η
    simp only [mem_inter_iff, mem_setOf_eq, abs_le, mem_Ioc, mem_Icc]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩
  unfold mo nu0
  rw [integral_indicator hset, Measure.restrict_restrict hset, sub, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  exact integral_ofReal

/-- 補題（中）：規格化した状態の x 微分 -/
theorem nst_dx (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) :
    deriv (fun x => nst R S s α β (x, q.2)) q.1 = ((1 / √((kap R S s α β).re) : ℝ) : ℂ) * psiTx R S s α β q :=
  ((psiT_dx hε hR S s α β q.1 q.2).const_mul _).deriv

theorem dens_real (F : ℝ × ℝ → ℂ) : ∫ q, (starRingEnd ℂ) (F q) * ((m q : ℂ) * F q) = ((∫ q, m q * ‖F q‖ ^ 2 : ℝ) : ℂ) := by
  have e : ∀ q, (starRingEnd ℂ) (F q) * ((m q : ℂ) * F q) = ((m q * ‖F q‖ ^ 2 : ℝ) : ℂ) := fun q => by
    have : (starRingEnd ℂ) (F q) * F q = ((‖F q‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_conj, normSq_eq_abs, ← Complex.norm_eq_abs]
    rw [mul_left_comm, this, ofReal_mul]
  simp only [e]
  exact integral_ofReal

/-- 定理（重）：密度の評価 -/
theorem dens_est (hε : 0 < ε) (hR : 0 < R) (he : ε ≤ e1 R B) (ho : Orb R B c P) (h : IsPkt ε R B c P Ψ) (hm : Pos M L m) (z : ∀ q : ℝ × ℝ, q.1 ≤ 0 → m q = 0) :
    |(∫ q, m q * ‖Ψ q‖ ^ 2) - ∫ η in (-(Real.pi / 2))..(Real.pi / 2), m (R * Real.cos η, c η)| ≤ Co R (Dd1 L B) (M * 1) (4 * M ^ 2 / R ^ 4) / k0 R B * √(√ε) := by
  obtain ⟨ι, S, s, α, β, g, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := e1_use hR he
  obtain ⟨κ0, k⟩ := div_kap hε hR he ho g (dens_win hε h1 hR h2 ho g hm z).2
  rw [mo_int, dens_real, ← ofReal_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← integral_mul_left] at k
  simp only [mul_one] at k ⊢
  refine le_trans (le_of_eq ?_) k
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  show m q * ‖nst R S s α β q‖ ^ 2 = 1 / (kap R S s α β).re * (m q * ‖psiT R S s α β q‖ ^ 2)
  unfold nst
  rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, _root_.sq_abs, div_pow, one_pow, Real.sq_sqrt κ0.le]
  ring

/-- 定理（重）：流れの評価 -/
theorem cur_est' (hε : 0 < ε) (hR : 0 < R) (he : ε ≤ e1 R B) (he2 : 2 * ε ≤ (R / 2) ^ 2) (ho : Orb R B c P) (h : IsPkt ε R B c P Ψ) (hm : Pos M L m)
    (z : ∀ q : ℝ × ℝ, q.1 ≤ 0 → m q = 0) :
    |(∫ q : ℝ × ℝ, m q * ((starRingEnd ℂ) (Ψ q) * (ε * deriv (fun x => Ψ (x, q.2)) q.1)).im) - ∫ η in (-(Real.pi / 2))..(Real.pi / 2), m (R * Real.cos η, c η) * -(R * Real.sin η)|
      ≤ Co R (Dd2 R M L B) (M * R) (128 * M ^ 2 / R ^ 2) / k0 R B * √(√ε) := by
  obtain ⟨ι, S, s, α, β, g, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := e1_use hR he
  obtain ⟨hi0, w⟩ := cur_win hε h1 hR he2 ho g hm z
  obtain ⟨κ0, k⟩ := div_kap hε hR he ho g w
  rw [mo_int, ← integral_mul_left] at k
  have e : ∀ q : ℝ × ℝ, ((1 / (kap R S s α β).re : ℝ) : ℂ) * ((starRingEnd ℂ) (psiT R S s α β q) * ((m q : ℂ) * (-I * ε * psiTx R S s α β q)))
      = (starRingEnd ℂ) (nst R S s α β q) * ((m q : ℂ) * (-I * ε * deriv (fun x => nst R S s α β (x, q.2)) q.1)) := fun q => by
    rw [nst_dx hε hR]
    unfold nst
    rw [map_mul, conj_ofReal]
    have : ((1 / (kap R S s α β).re : ℝ) : ℂ) = ((1 / √((kap R S s α β).re) : ℝ) : ℂ) * ((1 / √((kap R S s α β).re) : ℝ) : ℂ) := by
      rw [← ofReal_mul]
      congr 1
      rw [← _root_.sq, div_pow, one_pow, Real.sq_sqrt κ0.le]
    rw [this]
    ring
  have hi := hi0.const_mul (((1 / (kap R S s α β).re : ℝ) : ℂ))
  simp only [e] at k hi
  have re : (∫ q : ℝ × ℝ, (starRingEnd ℂ) (nst R S s α β q) * ((m q : ℂ) * (-I * ε * deriv (fun x => nst R S s α β (x, q.2)) q.1))).re
      = ∫ q : ℝ × ℝ, m q * ((starRingEnd ℂ) (nst R S s α β q) * (ε * deriv (fun x => nst R S s α β (x, q.2)) q.1)).im := by
    have h3 := integral_re (𝕜 := ℂ) hi
    refine h3.symm.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    show ((starRingEnd ℂ) (nst R S s α β q) * ((m q : ℂ) * (-I * ε * deriv (fun x => nst R S s α β (x, q.2)) q.1))).re
      = m q * ((starRingEnd ℂ) (nst R S s α β q) * (ε * deriv (fun x => nst R S s α β (x, q.2)) q.1)).im
    generalize (starRingEnd ℂ) (nst R S s α β q) = a
    generalize deriv (fun x => nst R S s α β (x, q.2)) q.1 = b
    have : a * ((m q : ℂ) * (-I * ε * b)) = (m q : ℂ) * (-I * (a * (ε * b))) := by ring
    rw [this, re_ofReal_mul]
    congr 1
    simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg]
  have k2 := (Complex.abs_re_le_abs _).trans k
  rw [sub_re, ofReal_re, re] at k2
  exact k2

end CFT.WavePacket
