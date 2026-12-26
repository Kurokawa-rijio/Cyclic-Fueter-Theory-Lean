/-
  VI.8-B：どの古典の宇宙も、Wheeler–DeWitt 方程式の厳密な解の半古典極限として現れる。

  定理（`orbit_realized`）：拘束面 h = 0 の上の流れ (q, P) で、x が恒等的に 0 でないものについて、x = R cos(η − η₀)（R > 0）で、
  どの ε > 0 でも ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ の厳密な C² 級の解 Ψ_ε があって、
  どの試験関数 b ∈ C_c^∞((x > 0) × ℝ²) でも W_ε(b) → ∫_{η₀−π/2}^{η₀+π/2}b̂(q(η), P(η))dη（ε → 0、部分列はとらない）。
-/
import CFT.Quantum.PacketTest

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy CFT.Semiclassical

/-- 一様な宇宙の Wheeler–DeWitt 方程式の、平面全体での C² 級の解（定義） -/
def Wdw (ε : ℝ) (Ψ : ℝ × ℝ → ℂ) : Prop := ContDiff ℝ 2 Ψ ∧ ∀ q : ℝ × ℝ,
  (ε : ℂ) ^ 2 * (deriv (deriv fun x => Ψ (x, q.2)) q.1 - deriv (deriv fun f => Ψ (q.1, f)) q.2) = ((q.1 ^ 2 - (1 - q.2 ^ 2) ^ 2 : ℝ) : ℂ) * Ψ q

theorem wdw_zero (ε : ℝ) : Wdw ε fun _ => 0 := ⟨contDiff_const, fun q => by simp⟩

/-- 補題（中）：すべての ε > 0 での族 -/
theorem pkt_family {R B : ℝ} (hR : 0 < R) {c P : ℝ → ℝ} (ho : Orb R B c P) :
    ∃ Ψ : ℝ → ℝ × ℝ → ℂ, (∀ ε, 0 < ε → Wdw ε (Ψ ε)) ∧ ∀ ε, 0 < ε → ε ≤ e1 R B → IsPkt ε R B c P (Ψ ε) := by
  have k : ∀ ε, ∃ Φ : ℝ × ℝ → ℂ, (0 < ε → Wdw ε Φ) ∧ (0 < ε → ε ≤ e1 R B → IsPkt ε R B c P Φ) := fun ε => by
    by_cases h : 0 < ε ∧ ε ≤ e1 R B
    · obtain ⟨Φ, hΦ⟩ := pkt_exists h.1 (e1_use hR h.2).1 ho
      exact ⟨Φ, fun _ => pkt_sol h.1 hR hΦ, fun _ _ => hΦ⟩
    · exact ⟨fun _ => 0, fun _ => wdw_zero ε, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Ψ h1 h2 using k
  exact ⟨Ψ, h1, h2⟩

/-- 定理（重・主）：VI.8-B -/
theorem orbit_realized {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (h : Flow e2 G2 U2 q P) (h0 : sym e2 G2 U2 (q 0) (P 0) = 0)
    (hx : (q 0).1 ≠ 0 ∨ P 0 (1, 0) ≠ 0) :
    ∃ R η0 : ℝ, 0 < R ∧ (∀ η, (q η).1 = R * Real.cos (η - η0)) ∧
      ∃ Ψ : ℝ → ℝ × ℝ → ℂ, (∀ ε, 0 < ε → Wdw ε (Ψ ε)) ∧
        ∀ b, Test Opos b → Tendsto (fun ε => wig volume (ε / 2) (Ψ ε) b) (𝓝[>] 0) (𝓝 (∫ η in (η0 - Real.pi / 2)..(η0 + Real.pi / 2), hat volume b (q η) (P η))) := by
  obtain ⟨R, η0, hR, x, p, ho⟩ := flow_orbit h h0 hx
  obtain ⟨Ψ, h1, h2⟩ := pkt_family hR ho
  refine ⟨R, η0, hR, x, Ψ, h1, fun b hb => ?_⟩
  obtain ⟨M, L, sb⟩ := test_sym hb
  obtain ⟨Y, x0, sp⟩ := test_supp hb
  rw [← bo_hat sp x p]
  exact pkt_limit hR ho h2 sb sp

end CFT.WavePacket
