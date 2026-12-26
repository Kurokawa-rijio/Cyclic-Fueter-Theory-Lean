/-
  半古典極限：厳密な解の族の W_ε(b) は、古典の軌道に沿った b̂ の積分に収束する（VI.8-B）。

  `IsPkt ε R B c P Ψ`：Ψ は、軌道 (c, P) の波束から作った厳密な解を κ^{−1/2} 倍したもの。
  定理（`pkt_limit`）：W_ε(b)[Ψ_ε] → ∫_{−π/2}^{π/2}b̂(γ(η))dη（ε → 0、部分列はとらない）。
-/
import CFT.Quantum.PacketError

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy CFT.Semiclassical

variable {ε R B M L Y : ℝ} {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} {c P : ℝ → ℝ} {Ψ : ℝ × ℝ → ℂ}

/-- 規格化した状態（定義） -/
noncomputable def nst {ι : Type} (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : ℂ :=
  ((1 / √((kap R S s α β).re) : ℝ) : ℂ) * psiT R S s α β q

/-- 軌道 (c, P) の波束から作った状態（定義） -/
def IsPkt (ε R B : ℝ) (c P : ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ), Good ε B (c 0) (P 0) S s α β ∧ Ψ = nst R S s α β

/-- ε の範囲（定義） -/
noncomputable def e1 (R B : ℝ) : ℝ := min 1 (min ((R / 2) ^ 2) ((R * Real.exp (-(Dk R B)) / 1600) ^ 2))

theorem e1_pos (hR : 0 < R) (B : ℝ) : 0 < e1 R B := by unfold e1; positivity

theorem e1_use (hR : 0 < R) (h : ε ≤ e1 R B) : ε ≤ 1 ∧ ε ≤ (R / 2) ^ 2 ∧ √ε ≤ R * Real.exp (-(Dk R B)) / 1600 := by
  unfold e1 at h
  obtain ⟨h1, h2⟩ := le_min_iff.1 h
  obtain ⟨h3, h4⟩ := le_min_iff.1 h2
  exact ⟨h1, h3, (Real.sqrt_le_left (by positivity)).2 h4⟩

theorem pkt_exists (hε : 0 < ε) (h1 : ε ≤ 1) (ho : Orb R B c P) : ∃ Ψ, IsPkt ε R B c P Ψ := by
  obtain ⟨ι, S, s, α, β, g⟩ := exists_packet hε h1 (ho.bc 0) (ho.bP 0)
  exact ⟨_, ι, S, s, α, β, g, rfl⟩

/-- 補題（軽）：実数倍 -/
theorem wig_mul (z : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) : wig volume t (fun q => (z : ℂ) * F q) b = (z ^ 2 : ℝ) * wig volume t F b := by
  unfold wig two
  rw [← integral_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [map_mul, conj_ofReal]
  push_cast
  ring

/-- 定理（重）：規格化した状態の評価 -/
theorem pkt_est (hε : 0 < ε) (hR : 0 < R) (he : ε ≤ e1 R B) (ho : Orb R B c P) (h : IsPkt ε R B c P Ψ) (hb : Sym M L b) {x0 : ℝ} (hs : Supp Y x0 b)
    (hY : ε / 2 * Y < x0) : ‖wig volume (ε / 2) Ψ b - ∫ η, bo' R Y b c P η ∂nu0‖ ≤ Ce M L Y R B / k0 R B * √(√ε) := by
  obtain ⟨ι, S, s, α, β, g, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := e1_use hR he
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
  have k := kap_lower hε hR ho.E g h3
  have k0p : 0 < k0 R B := by unfold k0; positivity
  have t0 : 0 < √ε := Real.sqrt_pos.2 hε
  set κ := (kap R S s α β).re with hκ
  have κ0 : 0 < κ := lt_of_lt_of_le (by positivity) k
  have m := main_est hε h1 hR h2 ho g hb hs hY
  rw [kap_real, ← hκ] at m
  have m2 := m.trans (Er_le hε h1 hR M0)
  have e : wig volume (ε / 2) (nst R S s α β) b - ∫ η, bo' R Y b c P η ∂nu0
      = ((1 / κ : ℝ) : ℂ) * (wig volume (ε / 2) (psiT R S s α β) b - (κ : ℂ) * ∫ η, bo' R Y b c P η ∂nu0) := by
    have w := wig_mul (b := b) (1 / √κ) (psiT R S s α β) (ε / 2)
    have : (1 / √κ) ^ 2 = 1 / κ := by rw [div_pow, one_pow, Real.sq_sqrt κ0.le]
    rw [this] at w
    have w' : wig volume (ε / 2) (nst R S s α β) b = ((1 / κ : ℝ) : ℂ) * wig volume (ε / 2) (psiT R S s α β) b := w
    have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr κ0.ne'
    rw [w', mul_sub, ← mul_assoc]
    push_cast
    rw [one_div_mul_cancel hκ', one_mul]
  rw [e, norm_mul, norm_real, Real.norm_eq_abs, _root_.abs_of_pos (by positivity : 0 < 1 / κ)]
  set u := √(√ε)
  have u2 : √ε = u ^ 2 := (Real.sq_sqrt t0.le).symm
  have u0 : 0 < u := Real.sqrt_pos.2 t0
  have C0 : 0 ≤ Ce M L Y R B * u ^ 3 := (norm_nonneg _).trans m2
  rw [u2] at k
  calc 1 / κ * _ ≤ 1 / (k0 R B * u ^ 2) * (Ce M L Y R B * u ^ 3) :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) k) m2 (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- 定理（重・主）：半古典極限 -/
theorem pkt_limit (hR : 0 < R) (ho : Orb R B c P) {Ψ : ℝ → ℝ × ℝ → ℂ} (h : ∀ ε, 0 < ε → ε ≤ e1 R B → IsPkt ε R B c P (Ψ ε)) (hb : Sym M L b) {x0 : ℝ}
    (hs : Supp Y x0 b) : Tendsto (fun ε => wig volume (ε / 2) (Ψ ε) b) (𝓝[>] 0) (𝓝 (∫ η, bo' R Y b c P η ∂nu0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have c1 : Continuous fun ε : ℝ => Ce M L Y R B / k0 R B * √(√ε) := by fun_prop
  have t1 : Tendsto (fun ε : ℝ => Ce M L Y R B / k0 R B * √(√ε)) (𝓝[>] 0) (𝓝 0) := by
    have := c1.tendsto 0
    simp only [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun ε : ℝ => ε / 2 * Y) (𝓝[>] 0) (𝓝 0) := by
    have := (by fun_prop : Continuous fun ε : ℝ => ε / 2 * Y).tendsto 0
    simp only [zero_div, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t1
  filter_upwards [self_mem_nhdsWithin, c2.eventually_lt_const hs.x0, Ioc_mem_nhdsWithin_Ioi (left_mem_Ico.2 (e1_pos hR B))] with ε h0 h1 h2
  exact pkt_est h0 hR h2.2 ho (h ε h0 h2.2) hb hs h1

/-- 定理（中）：厳密な解 -/
theorem pkt_sol (hε : 0 < ε) (hR : 0 < R) (h : IsPkt ε R B c P Ψ) : ContDiff ℝ 2 Ψ ∧ ∀ q : ℝ × ℝ,
    (ε : ℂ) ^ 2 * (deriv (deriv fun x => Ψ (x, q.2)) q.1 - deriv (deriv fun f => Ψ (q.1, f)) q.2) = ((q.1 ^ 2 - CFT.UniformStates.pot q.2 : ℝ) : ℂ) * Ψ q := by
  obtain ⟨ι, S, s, α, β, g, rfl⟩ := h
  refine ⟨contDiff_const.mul (psiT_c2 hε hR S s α β), fun q => ?_⟩
  have k := psiT_sol hε hR S s α β q
  unfold nst
  simp only [deriv_const_mul_field']
  linear_combination ((1 / √((kap R S s α β).re) : ℝ) : ℂ) * k

end CFT.WavePacket
