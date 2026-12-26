/-
  波束の選び方（VI.8-B の道具）。

  どの 0 < ε ≤ 1 でも、固有関数の有限和 s と係数 α, β があって、
  1/2 ≤ Σ|c_i|² ≤ 1、はじめの変調エネルギーは K₀ε 以下、Σ(E_i − R²)²|c_i|² ≤ K(B)ε（`exists_packet`）。
-/
import CFT.Quantum.PacketRayInt
import CFT.Quantum.PacketWigDiff

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy

variable {ε B : ℝ}

/-- はじめのエネルギーの定数（定義） -/
def K0c (B : ℝ) : ℝ := 80 * (1 + B ^ 2) + 1

/-- 選んだ波束の性質（定義） -/
structure Good (ε B c0 P0 : ℝ) {ι : Type} (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : Prop where
  le1 : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1
  ge : 1 / 2 ≤ ∑ i ∈ s, (α i ^ 2 + β i ^ 2)
  en : ∫ f, dens ε c0 P0 (S.ps α s f) (S.ps β s f) (S.ps1 α s f) (S.ps1 β s f) f ≤ K0c B * ε
  sp : ∑ i ∈ s, (S.E i - (P0 ^ 2 + V c0)) ^ 2 * (α i ^ 2 + β i ^ 2) ≤ KH B * ε

/-- 定理（中・主） -/
theorem exists_packet (hε : 0 < ε) (h1 : ε ≤ 1) {c0 P0 : ℝ} (hc : |c0| ≤ B) (hP : |P0| ≤ B) :
    ∃ (ι : Type) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ), Good ε B c0 P0 S s α β := by
  obtain ⟨ι, ⟨S⟩⟩ := eig_exists hε
  have a := initial_dens S hε h1 hc hP hε
  have m := (mass S hε c0 P0).eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨s, h2, h3⟩ := (a.and m).exists
  obtain ⟨Ca, na⟩ := ga_nice c0 P0 hε
  obtain ⟨Cb, nb⟩ := gb_nice c0 P0 hε
  have i0 : ∀ {C : ℝ} {g g1 g2 : ℝ → ℝ}, Nice C g g1 g2 → Integrable fun f => g f ^ 2 := fun {C g g1 g2} h =>
    (memℒp_two_iff_integrable_sq h.cont.1.aestronglyMeasurable).1 h.mem
  refine ⟨ι, S, s, S.co (ga ε c0 P0), S.co (gb ε c0 P0), ?_, h3.le, ?_, spread S hε h1 hc hP s⟩
  · have n := gR_one c0 P0 hε
    unfold gR at n
    rw [integral_add (i0 na) (i0 nb)] at n
    rw [Finset.sum_add_distrib, ← n]
    exact add_le_add (S.bessel na.mem s) (S.bessel nb.mem s)
  · unfold K0c
    linarith

end CFT.WavePacket
