/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第4段 (2026-11-22):
  部分分数展開の極限 (3b-2b) の第3段 — ℤ 上の和 (対称部分和)

  命題帳 QG7b-3b-2b-3: ℤ 上の和 Σ_{k∈ℤ} 1/(w - k) = π cot πw。
  ℤ 上の和は絶対収束しない (項 ~ 1/|k|) ため、`∑'` ではなく
  対称部分和 Σ_{|k|≤N} 1/(w - k) の極限として扱う。
  対称部分和は 1/w + Σ_{j<N} (1/(w-(j+1)) + 1/(w+(j+1)))
  = 1/w + Σ_{j<N} 2w/(w² - (j+1)²) と書け、3b-2b-2c の
  π cot πz - 1/z = Σ_{j≥1} 2z/(z² - j²) と合わせると
  対称部分和 → π cot πw が得られる。
  差の形 (3b-3 の鎖の和への組立てで使う) も同時に示す:
  Σ_{|k|≤N} (1/(z₁-k) - 1/(z₂-k)) → π cot πz₁ - π cot πz₂。

  注意: ℤ 上の `∑'` が存在するのは差の形 (項 ~ 1/k²) であって、
  1/(w-k) 単体ではない。この段では対称部分和の極限だけを扱い、
  差の `∑'` への移行は 3b-3 (鎖の和への組立て) に回す。
  対称部分和の収束は数値で照合済み
  (w = 0.3+0.2i、2.5+0.1i、0.7-1.1i、0.5 で誤差 ~ C/N;
   差の形も同様)。
  定理 4 件。
-/
import CFT.Quantum.QG7bPartialFractionsDeriv
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- 対称部分和の有限恒等式:
    Σ_{|k|≤N} 1/(z-k) = 1/z + Σ_{j<N} (1/(z-(j+1)) + 1/(z+(j+1)))。
    両端の項を insert で剥がす帰納法。 -/
theorem qg7b_sym_sum_eq {z : ℂ} (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 1 / (z - (k : ℂ))
      = 1 / z + ∑ j ∈ Finset.range N,
          (1 / (z - ((j : ℂ) + 1)) + 1 / (z + ((j : ℂ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) (((N + 1 : ℕ) : ℤ))
        = insert (-((N + 1 : ℕ) : ℤ))
            (insert (((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hmem1 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro h
      rw [Finset.mem_Icc] at h
      push_cast at h
      omega
    have hmem2 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert (((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_Icc] at h
      push_cast at h
      omega
    rw [hset, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih,
      Finset.sum_range_succ]
    push_cast
    ring

/-- 球の点はどの整数とも一致しない (分離条件と r < ‖w‖ から)。
    k = 0 は qg7b_ball_ne_zero、k ≠ 0 は ‖w - z‖ ≤ r < δ ≤ ‖w - k‖ による。 -/
theorem qg7b_ball_ne_int {w z : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz : z ∈ Metric.ball w r) :
    ∀ k : ℤ, z ≠ (k : ℂ) := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero]
    exact qg7b_ball_ne_zero hrw (Metric.ball_subset_closedBall hz)
  · intro hzk
    have hdist : ‖w - z‖ ≤ r := by
      have h := Metric.mem_ball.mp hz
      rw [dist_eq_norm, norm_sub_rev] at h
      exact le_of_lt h
    have hsep' := hsep k hk0
    rw [← hzk] at hsep'
    linarith

/-- ℤ 上の和 (対称部分和): Σ_{|k|≤N} 1/(z-k) → π cot πz (球の内点で)。
    有限恒等式と 1/(z-(j+1)) + 1/(z+(j+1)) = 2z/(z²-(j+1)²) により
    1/z + Σ_{j<N} 2z/(z²-(j+1)²) と書き、3b-2b-1 の収束と
    3b-2b-2c の部分分数展開 π cot πz - 1/z = Σ 2z/(z²-j²) で結ぶ。 -/
theorem qg7b_sym_sum_tendsto {w z : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz : z ∈ Metric.ball w r) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 1 / (z - (k : ℂ)))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot (Real.pi * z))) := by
  have hzne : ∀ k : ℤ, z ≠ (k : ℂ) := qg7b_ball_ne_int hδ hrδ hrw hsep hz
  have hw2 : ∀ j : ℕ, z ^ 2 ≠ ((j : ℂ) + 1) ^ 2 := by
    intro j h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
    · apply hzne ((j + 1 : ℕ) : ℤ)
      push_cast
      exact h1
    · apply hzne (-((j + 1 : ℕ) : ℤ))
      push_cast
      exact h1
  have hsum : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 1 / (z - (k : ℂ))
        = 1 / z + ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2) := by
    intro N
    rw [qg7b_sym_sum_eq hzne N]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h1 : z ≠ (j : ℂ) + 1 := by
      have h := hzne ((j + 1 : ℕ) : ℤ)
      push_cast at h
      exact h
    have h2 : z ≠ -((j : ℂ) + 1) := by
      have h := hzne (-((j + 1 : ℕ) : ℤ))
      push_cast at h
      exact h
    exact qg7b_pf_term h1 h2
  have hlim : Tendsto
      (fun N : ℕ => 1 / z + ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (1 / z + ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))) :=
    Filter.Tendsto.const_add _ (qg7b_pf_tsum_tendsto hw2)
  have hcot := qg7b_partial_fraction_cot hr hδ hrδ hrw hsep hz
  have htarget : (Real.pi : ℂ) * Complex.cot (Real.pi * z)
      = 1 / z + ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2) := by
    have hcot' : Complex.cot (Real.pi * z)
        = Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := rfl
    rw [hcot', ← mul_div_assoc, ← hcot]
    ring
  rw [htarget]
  exact Filter.Tendsto.congr (fun N => (hsum N).symm) hlim

/-- 差の形 (3b-3 への橋): 対称部分和の差は π cot の差に収束する。 -/
theorem qg7b_sym_sum_diff_tendsto {w z₁ z₂ : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2) (hrw : r < ‖w‖)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖)
    (hz₁ : z₁ ∈ Metric.ball w r) (hz₂ : z₂ ∈ Metric.ball w r) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / (z₁ - (k : ℂ)) - 1 / (z₂ - (k : ℂ))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot (Real.pi * z₁)
        - (Real.pi : ℂ) * Complex.cot (Real.pi * z₂))) := by
  have h := (qg7b_sym_sum_tendsto hr hδ hrδ hrw hsep hz₁).sub
    (qg7b_sym_sum_tendsto hr hδ hrδ hrw hsep hz₂)
  exact Filter.Tendsto.congr (fun N => (Finset.sum_sub_distrib).symm) h

end CFT.QG7b
