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

/-- 並べ直した λ = x² + β（定義） -/
noncomputable def G (g : ℝ → ℝ) (x β : ℝ) : ℝ := g (x ^ 2 + β)

theorem lev_range (g : ℝ → ℝ) (k b : ℕ) :
    lev g k b = ∑ s ∈ range (min k b + 1), ((k + b - 2 * s + 1 : ℕ) : ℝ) * g (lam k (k + b - 2 * s)) :=
  Fin.sum_univ_eq_sum_range (fun s => ((k + b - 2 * s + 1 : ℕ) : ℝ) * g (lam k (k + b - 2 * s))) (min k b + 1)

/-- 補題（易）：λ の値 -/
theorem lam_eq {k n : ℕ} {x β : ℝ} (h : (k : ℝ) * (k + 2) / 2 + (n : ℝ) * (n + 2) / 2 - 2 = x ^ 2 + β) (g : ℝ → ℝ) : g (lam k n) = G g x β := by
  unfold lam G; rw [h]

theorem lev_zero (g : ℝ → ℝ) (k : ℕ) : lev g k 0 = ((k : ℝ) + 1) * G g ((k : ℝ) + 1) (-3) := by
  rw [lev_range, Nat.min_zero, sum_range_succ, sum_range_zero, zero_add,
    lam_eq (x := (k : ℝ) + 1) (β := -3) (by push_cast [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]; ring)]
  push_cast [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
  ring

/-- 補題（中）：b = 4 の成分（二つの随伴表現の合成のうち重さ 4）。小さい k では、足りない成分がちょうど打ち消し合う -/
theorem lev_four (g : ℝ → ℝ) (k : ℕ) :
    lev g k 4 = ((k : ℝ) - 3) * G g ((k : ℝ) - 1) 1 + ((k : ℝ) - 1) * G g k (-2) + ((k : ℝ) + 1) * G g ((k : ℝ) + 1) (-3)
      + ((k : ℝ) + 3) * G g ((k : ℝ) + 2) (-2) + ((k : ℝ) + 5) * G g ((k : ℝ) + 3) 1 := by
  rw [lev_range]
  rcases k with _ | _ | _ | _ | k
  · simp only [G, lam]; norm_num [sum_range_succ]
  · simp only [G, lam]; norm_num [sum_range_succ]
  · simp only [G, lam]; norm_num [sum_range_succ]; ring
  · simp only [G, lam]; norm_num [sum_range_succ]; ring
  · have h2 : min (k + 1 + 1 + 1 + 1) 4 = 4 := by omega
    rw [h2, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, show k + 1 + 1 + 1 + 1 + 4 - 2 * 0 = k + 8 by omega,
      show k + 1 + 1 + 1 + 1 + 4 - 2 * 1 = k + 6 by omega, show k + 1 + 1 + 1 + 1 + 4 - 2 * 2 = k + 4 by omega, show k + 1 + 1 + 1 + 1 + 4 - 2 * 3 = k + 2 by omega,
      show k + 1 + 1 + 1 + 1 + 4 - 2 * 4 = k by omega,
      lam_eq (x := (k : ℝ) + 7) (β := 1) (by push_cast; ring), lam_eq (x := (k : ℝ) + 6) (β := -2) (by push_cast; ring),
      lam_eq (x := (k : ℝ) + 5) (β := -3) (by push_cast; ring), lam_eq (x := (k : ℝ) + 4) (β := -2) (by push_cast; ring),
      lam_eq (x := (k : ℝ) + 3) (β := 1) (by push_cast; ring)]
    push_cast
    rw [show (k : ℝ) + 1 + 1 + 1 + 1 - 1 = k + 3 by ring, show (k : ℝ) + 1 + 1 + 1 + 1 = k + 4 by ring, show (k : ℝ) + 4 + 1 = k + 5 by ring,
      show (k : ℝ) + 4 + 2 = k + 6 by ring, show (k : ℝ) + 4 + 3 = k + 7 by ring]
    ring

/-- 揺らぎのエネルギーの重み（定義）：水準 k までの和。右の重複 k + 1 をかけ、ベクトル（b = 4, 2, 0）からスカラー（b = 2）を引く -/
noncomputable def modes (g : ℝ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ range K, ((k : ℝ) + 1) * ((lev g k 4 + lev g k 2 + lev g k 0) - lev g k 2)

/-- 並べ直した項（定義） -/
noncomputable def R (g : ℝ → ℝ) (x : ℝ) : ℝ := 2 * (x ^ 2 - 4) * G g x 1 + 2 * (x ^ 2 - 1) * G g x (-2) + 2 * x ^ 2 * G g x (-3)

/-- 定理（重・主）：重複度の並べ直し。どの g でも、K までの和は Σ_{n=1}^K R(n) − 4g(1) − g(−2) と、K の近くの項の和 -/
theorem reindex (g : ℝ → ℝ) (K : ℕ) : modes g K = ∑ m ∈ range K, R g ((m : ℝ) + 1) - 4 * g 1 - g (-2)
    + (-(((K : ℝ) - 1) ^ 2 - 4) * G g ((K : ℝ) - 1) 1 - ((K : ℝ) ^ 2 - 4) * G g K 1 - ((K : ℝ) ^ 2 - 1) * G g K (-2)
      + (((K : ℝ) + 1) ^ 2 - 1) * G g ((K : ℝ) + 1) (-2) + (((K : ℝ) + 1) ^ 2 - 4) * G g ((K : ℝ) + 1) 1
      + (((K : ℝ) + 2) ^ 2 - 4) * G g ((K : ℝ) + 2) 1) := by
  induction K with
  | zero =>
    simp only [modes, range_zero, sum_empty, G, CharP.cast_eq_zero]
    norm_num
    ring
  | succ K ih =>
    have e1 : modes g (K + 1) = modes g K + ((K : ℝ) + 1) * ((lev g K 4 + lev g K 2 + lev g K 0) - lev g K 2) := by
      rw [modes, sum_range_succ]; rfl
    rw [e1, ih, sum_range_succ, lev_four, lev_zero]
    push_cast
    rw [show (K : ℝ) + 1 - 1 = K by ring, show (K : ℝ) + 1 + 1 = K + 2 by ring, show (K : ℝ) + 1 + 2 = K + 3 by ring]
    unfold R
    ring

end CFT.MeronModeCount
