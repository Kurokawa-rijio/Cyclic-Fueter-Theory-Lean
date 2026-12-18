/-
  II.3 の小命題 (b)：球対称な断面の「相」は、r が 0 にならない区間の上で一つに決まる。

  各点で、平坦相 1 − r′² = 0 か S³ 相 1 − r′² = r²/ℓ²（`phase_form` の二つの場合）。r ≠ 0 なら二つは
  同時には成り立たないので、関数 h = (1 − r′²)ℓ²/r²（値は 0 か 1）が連続であることと
  中間値の定理（`CFT.Z5.const_of_discrete`）から、区間全体で同じ相になる。
  r = 0 の点（極）をまたぐときの扱いは別の小命題 (d)。
-/
import CFT.Spherical.StaticDumbbellNonexistence

namespace CFT.SlicePhase

open Set

/-- II.3 (b)（定理・中）：区間 (p, q) で r, r′ が微分可能、r ≠ 0、各点で平坦相か S³ 相なら、
    区間全体で平坦相（1 − r′² ≡ 0）か、区間全体で S³ 相（1 − r′² ≡ r²/ℓ²）。
    仮定：ℓ ≠ 0、r ≠ 0（極を含まない区間）、各点での相の二択 -/
theorem phase_constant (l p q : ℝ) (hl : l ≠ 0) (r rd rdd : ℝ → ℝ)
    (hr : ∀ s ∈ Ioo p q, HasDerivAt r (rd s) s) (hrd : ∀ s ∈ Ioo p q, HasDerivAt rd (rdd s) s)
    (hr0 : ∀ s ∈ Ioo p q, r s ≠ 0)
    (hphase : ∀ s ∈ Ioo p q, 1 - rd s ^ 2 = 0 ∨ 1 - rd s ^ 2 = r s ^ 2 / l ^ 2) :
    (∀ s ∈ Ioo p q, 1 - rd s ^ 2 = 0) ∨ (∀ s ∈ Ioo p q, 1 - rd s ^ 2 = r s ^ 2 / l ^ 2) := by
  have hrc : ContinuousOn r (Ioo p q) := fun s hs => (hr s hs).continuousAt.continuousWithinAt
  have hrdc : ContinuousOn rd (Ioo p q) := fun s hs => (hrd s hs).continuousAt.continuousWithinAt
  set f : ℝ → ℝ := fun s => (1 - rd s ^ 2) * l ^ 2 / r s ^ 2 with hfdef
  have hfc : ContinuousOn f (Ioo p q) := by
    apply ContinuousOn.div
    · exact (continuousOn_const.sub (hrdc.pow 2)).mul continuousOn_const
    · exact hrc.pow 2
    · intro s hs; exact pow_ne_zero 2 (hr0 s hs)
  have hval : ∀ s ∈ Ioo p q, (1 - rd s ^ 2 = 0 → f s = 0) ∧ (1 - rd s ^ 2 = r s ^ 2 / l ^ 2 → f s = 1) := by
    intro s hs
    have hrs := hr0 s hs
    refine ⟨fun h => by simp [hfdef, h], fun h => ?_⟩
    simp only [hfdef]
    rw [h]
    first | (field_simp; done) | (field_simp; ring1)
  have hv : ∀ s ∈ Ioo p q, f s = 0 ∨ f s ^ 2 = 1 := by
    intro s hs
    rcases hphase s hs with h | h
    · exact Or.inl ((hval s hs).1 h)
    · right; rw [(hval s hs).2 h]; norm_num
  by_cases hne : ∃ s0, s0 ∈ Ioo p q
  · obtain ⟨s0, hs0⟩ := hne
    have hc := CFT.Z5.const_of_discrete p q f hfc hv
    rcases hphase s0 hs0 with h0 | h0
    · left
      intro s hs
      have hfs : (1 - rd s ^ 2) * l ^ 2 / r s ^ 2 = 0 := by
        have := hc s hs s0 hs0
        rw [(hval s0 hs0).1 h0] at this
        exact this
      rcases div_eq_zero_iff.mp hfs with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 (pow_ne_zero 2 hl)
      · exact absurd h1 (pow_ne_zero 2 (hr0 s hs))
    · right
      intro s hs
      have hfs : (1 - rd s ^ 2) * l ^ 2 / r s ^ 2 = 1 := by
        have := hc s hs s0 hs0
        rw [(hval s0 hs0).2 h0] at this
        exact this
      rw [div_eq_one_iff_eq (pow_ne_zero 2 (hr0 s hs))] at hfs
      rw [eq_div_iff (pow_ne_zero 2 hl)]
      exact hfs
  · left
    intro s hs
    exact absurd ⟨s, hs⟩ hne

end CFT.SlicePhase
