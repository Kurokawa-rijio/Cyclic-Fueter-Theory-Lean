/-
  IX.34 の 5 段目(前半):C² 級の正方形 g の、C² 級の持ち上げ Q

  g : ℝ² → S² が C² 級で、単位正方形の縁で i のとき、[0,1]² を含む開集合 O の上の C² 級の Q で
    |Q| = 1、[0,1]² の上で Q i = g Q、三辺 x = 0、y = 0、y = 1 で Q = 1
  となるものがある(`exists_smooth_lift`)。Q は 1 段目と同じ、となりどうしの回転の積。
-/
import CFT.Quantum.HopfDegree
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace CFT.HopfDeg

open Quaternion Set

/-- R(a, b) は、b ∈ S² で |a − b| < 2 の範囲で C² 級 -/
theorem contDiffOn_rot {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set Z}
    {a b : Z → ℍ[ℝ]} (ha : ContDiffOn ℝ 2 a s) (hb : ContDiffOn ℝ 2 b s)
    (h2 : ∀ z ∈ s, IsS2 (b z)) (hd : ∀ z ∈ s, ‖a z - b z‖ < 2) :
    ContDiffOn ℝ 2 (fun z => rot (a z) (b z)) s := by
  have h1 : ContDiffOn ℝ 2 (fun z => 1 - a z * b z) s := contDiffOn_const.sub (ha.mul hb)
  have h0 : ∀ z ∈ s, 1 - a z * b z ≠ 0 := fun z hz => one_sub_ne (h2 z hz) (hd z hz)
  exact ((h1.norm ℝ h0).inv fun z hz => norm_ne_zero_iff.mpr (h0 z hz)).smul h1

/-- **C² 級の持ち上げ**(縁の条件は三辺 x = 0、y = 0、y = 1 だけでよい) -/
theorem exists_smooth_lift {g : ℝ × ℝ → ℍ[ℝ]} (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = qi ∧ g (t, 0) = qi ∧ g (t, 1) = qi) :
    ∃ (O : Set (ℝ × ℝ)) (Q : ℝ × ℝ → ℍ[ℝ]), IsOpen O ∧ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ O
      ∧ ContDiffOn ℝ 2 Q O ∧ (∀ z ∈ O, ‖Q z‖ = 1)
      ∧ (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q z * qi = g z * Q z)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1, Q (0, t) = 1 ∧ Q (t, 0) = 1 ∧ Q (t, 1) = 1 := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous hg.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hu 2 two_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn1 : 0 < n := by exact_mod_cast hn0
  let G : ℝ → ℝ → ℍ[ℝ] := fun t y => g (t, y)
  let O : Set (ℝ × ℝ) := ⋂ k ∈ Finset.range n,
    {z | ‖G ((k + 1 : ℕ) / n * z.1) z.2 - G ((k : ℕ) / n * z.1) z.2‖ < 2}
  have hsm : ∀ k : ℕ, ContDiff ℝ 2 fun z : ℝ × ℝ => G ((k : ℕ) / n * z.1) z.2 := fun k =>
    hg.comp ((contDiff_const.mul contDiff_fst).prod contDiff_snd)
  have hO : IsOpen O := isOpen_biInter_finset fun k _ =>
    isOpen_lt ((hsm (k + 1)).continuous.sub (hsm k).continuous).norm continuous_const
  have hOm : ∀ z ∈ O, ∀ k < n,
      ‖G ((k + 1 : ℕ) / n * z.1) z.2 - G ((k : ℕ) / n * z.1) z.2‖ < 2 := by
    intro z hz k hk
    exact mem_iInter₂.mp hz k (Finset.mem_range.mpr hk)
  have hsq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    refine mem_iInter₂.mpr fun k hk => ?_
    have hk : k < n := Finset.mem_range.mp hk
    have h := hu ((k + 1 : ℕ) / n * t, y) ⟨frac_mem hn1 hk ht, hy⟩
      ((k : ℕ) / n * t, y) ⟨frac_mem hn1 hk.le ht, hy⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have e : ((k + 1 : ℕ) : ℝ) / n * t - (k : ℕ) / n * t = t / n := by
          push_cast; field_simp; ring
        rw [e, abs_of_nonneg (div_nonneg ht.1 hn0.le)]
        calc t / n ≤ 1 / n := by gcongr; exact ht.2
          _ < δ := by
            rw [div_lt_iff₀ hδ] at hn
            rw [div_lt_iff₀ hn0]; linarith)
    rwa [dist_eq_norm] at h
  have key : ∀ k ≤ n, ContDiffOn ℝ 2 (fun z : ℝ × ℝ => liftN G n k z.1 z.2) O
      ∧ (∀ z ∈ O, ‖liftN G n k z.1 z.2‖ = 1)
      ∧ ∀ z ∈ O, liftN G n k z.1 z.2 * G 0 z.2 = G ((k : ℕ) / n * z.1) z.2 * liftN G n k z.1 z.2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨contDiffOn_const, fun z _ => norm_one, fun z _ => ?_⟩
      simp [liftN]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2, i3⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k < n := hk
      refine ⟨?_, ?_, ?_⟩
      · exact (contDiffOn_rot (hsm (k + 1)).contDiffOn (hsm k).contDiffOn (fun z _ => hS _)
          (fun z hz => hOm z hz k hk')).mul i1
      · intro z hz
        rw [liftN, norm_mul, rot_norm (hS _) (hOm z hz k hk'), i2 z hz, one_mul]
      · intro z hz
        rw [liftN, mul_assoc, i3 z hz, ← mul_assoc, rot_mul (hS _) (hS _), mul_assoc]
  have hone : ∀ t y, (∀ k ≤ n, G ((k : ℕ) / n * t) y = qi) → ∀ k ≤ n, liftN G n k t y = 1 := by
    intro t y h k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [liftN, ih (Nat.le_of_succ_le hk), mul_one, h _ hk, h _ (Nat.le_of_succ_le hk),
        rot_self qi_sphere]
  obtain ⟨k1, k2, k3⟩ := key n le_rfl
  refine ⟨O, fun z => liftN G n n z.1 z.2, hO, hsq, k1, k2, ?_, ?_⟩
  · intro z hz
    have h := k3 z (hsq hz)
    rw [div_self hn0.ne', one_mul, show G 0 z.2 = qi from (hb _ hz.2).1] at h
    exact h
  · intro t ht
    refine ⟨hone _ _ (fun k _ => ?_) n le_rfl, hone _ _ (fun k hk => ?_) n le_rfl,
      hone _ _ (fun k hk => ?_) n le_rfl⟩
    · rw [mul_zero]; exact (hb t ht).1
    · exact (hb _ (frac_mem hn1 hk ht)).2.1
    · exact (hb _ (frac_mem hn1 hk ht)).2.2

end CFT.HopfDeg -- IX.34
