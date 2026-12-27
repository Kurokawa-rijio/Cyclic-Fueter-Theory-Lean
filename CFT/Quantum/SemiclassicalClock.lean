/-
  古典の軌道の実現と、時計 x の読み方（VI.8 の B と C、同じ Ψ で）。

  一様な宇宙の流れで、h = 0 をみたし、x が恒等的に 0 でない軌道 (q, P) について（`orbit_clock`）：
  x(η) = R cos(η − η₀)、R > 0 で、Wheeler–DeWitt 方程式の C² 級の厳密解の族 Ψ_ε があって、
  （B）W_ε(b) → ∫b̂(q(η), P(η))dη（x > 0 の間、η₀ − π/2 から η₀ + π/2 まで）
  （C）0 < x_* < R、枝 σ = ±1（σ は P_x の符号。σ = 1 は x が減る枝）で、x が x_* の近くにあるという条件のもとでの g(f) の期待値は、
       窓を固定して ε → 0 とし、そのあと窓を x_* に縮めると g(f(η_*)) に近づく。η_* = η₀ + σ arccos(x_*/R) は、枝 σ の上で x(η_*) = x_* となる時刻。
-/
import CFT.Quantum.PacketRealize
import CFT.Quantum.PacketClock

namespace CFT.WavePacket

open MeasureTheory Set Filter Topology CFT.ModEnergy CFT.Semiclassical

/-- 補題（軽）：η_* での時計の値と、枝での速さの向き -/
theorem clock_time {R η0 x0 σ : ℝ} (hR : 0 < R) (hx : x0 ∈ Ioo 0 R) (hσ : σ = 1 ∨ σ = -1) :
    R * Real.cos (η0 + σ * Real.arccos (x0 / R) - η0) = x0 := by
  have h1 : Real.cos (η0 + σ * Real.arccos (x0 / R) - η0) = Real.cos (Real.arccos (x0 / R)) := by
    rw [add_sub_cancel_left]
    rcases hσ with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, Real.cos_neg]
  have h0 : 0 ≤ x0 / R := div_nonneg hx.1.le hR.le
  rw [h1, Real.cos_arccos (by linarith) ((div_le_one hR).2 hx.2.le), mul_div_cancel₀ _ hR.ne']

/-- 定理（重・主）：VI.8 の B と C -/
theorem orbit_clock {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (h : Flow e2 G2 U2 q P) (h0 : sym e2 G2 U2 (q 0) (P 0) = 0)
    (hx : (q 0).1 ≠ 0 ∨ P 0 (1, 0) ≠ 0) :
    ∃ R η0 : ℝ, 0 < R ∧ (∀ η, (q η).1 = R * Real.cos (η - η0)) ∧
      ∃ Ψ : ℝ → ℝ × ℝ → ℂ, (∀ ε, 0 < ε → Wdw ε (Ψ ε)) ∧
        (∀ b, Test Opos b → Tendsto (fun ε => wig volume (ε / 2) (Ψ ε) b) (𝓝[>] 0) (𝓝 (∫ η in (η0 - Real.pi / 2)..(η0 + Real.pi / 2), hat volume b (q η) (P η)))) ∧
        ∀ (g : ℝ → ℝ) (x0 σ : ℝ), BL g → x0 ∈ Ioo 0 R → σ = 1 ∨ σ = -1 → (q (η0 + σ * Real.arccos (x0 / R))).1 = x0 ∧
          ∀ δ, 0 < δ → ∃ w, 0 < w ∧ ∀ χ, Win R χ → (∃ x, χ x ≠ 0) → (∀ x, χ x ≠ 0 → |x - x0| < w) →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), |cond σ ε R χ g (Ψ ε) - g (q (η0 + σ * Real.arccos (x0 / R))).2| < δ := by
  obtain ⟨R, η0, hR, x, p, ho⟩ := flow_orbit h h0 hx
  obtain ⟨Ψ, h1, h2⟩ := pkt_family hR ho
  refine ⟨R, η0, hR, x, Ψ, h1, fun b hb => ?_, fun g x0 σ hg hx0 hσ => ⟨?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨M, L, sb⟩ := test_sym hb
    obtain ⟨Y, x1, sp⟩ := test_supp hb
    rw [← bo_hat sp x p]
    exact pkt_limit hR ho h2 sb sp
  · rw [x, clock_time hR hx0 hσ]
  · have k := clock_reading hR ho h2 hg hx0 hσ hδ
    have e : η0 - -(σ * Real.arccos (x0 / R)) = η0 + σ * Real.arccos (x0 / R) := sub_neg_eq_add _ _
    simp only [e] at k
    exact k

end CFT.WavePacket
