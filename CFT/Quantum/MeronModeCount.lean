import CFT.Quantum.MeronSpectrum
import CFT.Quantum.MeronModeSum

/-!
# メロンの重複度の並べ直し（V.7′ の部品）

水準 k（右の重複 k + 1）のモードの和 Σ_k (k+1) Σ_j g(λ_j)（λ = ½k(k+2) + ½n(n+2) − 2）を、n = √(λ + 定数) で並べ直して
`MeronModeSum.B` の重みにする。g は固有値の任意の関数で、和は k < K の有限和で比べ、境界の項を残す。
-/

namespace CFT.MeronModeCount

open CFT.Sl2Strings CFT.MeronSpectrum Finset

/-- 固有値（定義、実数）：λ(k, n) = ½k(k+2) + ½n(n+2) − 2 -/
noncomputable def lam (k n : ℕ) : ℝ := (k : ℝ) * (k + 2) / 2 + (n : ℝ) * (n + 2) / 2 - 2

/-- 水準 k の寄与（定義）：重さ b の成分についての、固有ベクトル全部の和 -/
noncomputable def lev (g : ℝ → ℝ) (k b : ℕ) : ℝ := ∑ s : Fin (min k b + 1), ((k + b - 2 * (s : ℕ) + 1 : ℕ) : ℝ) * g (lam k (k + b - 2 * s))

/-- 定理（中）：固有ベクトルの添字 Idx の上の和 = Σ_q lev -/
theorem idx_sum {Q : Type*} [Fintype Q] (g : ℝ → ℝ) (k : ℕ) (b : Q → ℕ) : ∑ j : Idx k b, g (lam k (wt k b j)) = ∑ q, lev g k (b q) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- 並べ直した λ：n² + β（定義） -/
noncomputable def G (g : ℝ → ℝ) (n : ℕ) (β : ℝ) : ℝ := g ((n : ℝ) ^ 2 + β)

theorem lev_zero (g : ℝ → ℝ) (k : ℕ) : lev g k 0 = ((k : ℝ) + 1) * G g (k + 1) (-3) := by
  simp only [lev, G, lam, Nat.min_zero, Fin.sum_univ_one, Fin.isValue]
  congr 2
  · simp
  · push_cast [Fin.val_zero]; simp; ring

/-- 補題（中）：b = 2（随伴表現）。k = 0 のとき、J = l の成分と J = l − 1 の成分は足しても 0 になる形で書ける -/
theorem lev_two (g : ℝ → ℝ) (k : ℕ) :
    lev g k 2 = ((k : ℝ) - 1) * G g k (-2) + ((k : ℝ) + 1) * G g (k + 1) (-3) + ((k : ℝ) + 3) * G g (k + 2) (-2) := by
  rcases k with _ | _ | k
  · simp only [lev, G, lam, Nat.zero_min, Fin.sum_univ_one, Fin.isValue]
    norm_num
    ring
  · simp only [lev, G, lam, show min (0 + 1) 2 = 1 from rfl, Fin.sum_univ_two]
    norm_num
    ring
  · have h2 : min (k + 1 + 1) 2 = 2 := by omega
    simp only [lev, G, lam]
    rw [show (∑ s : Fin (min (k + 1 + 1) 2 + 1), ((k + 1 + 1 + 2 - 2 * (s : ℕ) + 1 : ℕ) : ℝ)
        * g (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) + 2) / 2 + ((k + 1 + 1 + 2 - 2 * (s : ℕ) : ℕ) : ℝ) * ((k + 1 + 1 + 2 - 2 * (s : ℕ) : ℕ) + 2) / 2 - 2))
        = ∑ s ∈ range 3, ((k + 1 + 1 + 2 - 2 * s + 1 : ℕ) : ℝ)
        * g (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) + 2) / 2 + ((k + 1 + 1 + 2 - 2 * s : ℕ) : ℝ) * ((k + 1 + 1 + 2 - 2 * s : ℕ) + 2) / 2 - 2) by
      rw [Fin.sum_univ_eq_sum_range (fun s => ((k + 1 + 1 + 2 - 2 * s + 1 : ℕ) : ℝ)
        * g (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) + 2) / 2 + ((k + 1 + 1 + 2 - 2 * s : ℕ) : ℝ) * ((k + 1 + 1 + 2 - 2 * s : ℕ) + 2) / 2 - 2)), h2]]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, show k + 1 + 1 + 2 - 2 * 0 = k + 4 by omega,
      show k + 1 + 1 + 2 - 2 * 1 = k + 2 by omega, show k + 1 + 1 + 2 - 2 * 2 = k by omega]
    push_cast
    ring_nf

end CFT.MeronModeCount
