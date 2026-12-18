/-
  I.7 の小命題 (c)：接続の微分 dA（`CFT.AlphaI_AW.dA`）の連鎖律が実際の微分であることの 1 変数の核。

  A_i = a(s) i σ·(p × e_i) + …、s = |p|²。p_j 方向の切り口 t ↦ p + t e_j で、c = Σ_{l≠j} p_l²、q = p_j とおくと
  s(t) = c + (q + t)²。また (p + t e_j) × e_i の第 l 成分は (p × e_i)_l + t (e_j × e_i)_l。示すこと：
    (c1) d/dt a(s(t)) = a′(s) · 2q（連鎖律、∂_j a = 2p_j a′）
    (c2) d/dt [a(s(t)) · (P + δ t)] = 2q a′ P + a δ（P = (p × e_i)_l、δ = (e_j × e_i)_l）
  これは `dA` の係数 (2p_j a′) (p × e_i)_l + a (e_j × e_i)_l と一致する。
    (c3) Berry 接続の a(s) = 1/(2E(E + m))（E = √(m² + s)）について、a′ は `berry_deriv` の値。
-/
import CFT.Foundations.BerryWignerConnections
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace CFT.BerryChain

/-- I.7 (c1)（計算・軽）：t ↦ a(c + (q + t)²) の t = 0 での微分は a′ · 2q。
    仮定：a は c + q² で微分可能（微分 a′） -/
theorem a_comp_deriv (a : ℝ → ℝ) (a' c q : ℝ) (ha : HasDerivAt a a' (c + q ^ 2)) :
    HasDerivAt (fun t => a (c + (q + t) ^ 2)) (a' * (2 * q)) 0 := by
  have hf : HasDerivAt (fun t : ℝ => c + (q + t) ^ 2) (2 * q) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_add q).pow 2).const_add c
    refine this.congr_deriv ?_
    first | (simp; done) | (norm_num; done) | (norm_num; ring1) | ring1
  have ha' : HasDerivAt a a' ((fun t : ℝ => c + (q + t) ^ 2) 0) := by
    show HasDerivAt a a' (c + (q + 0) ^ 2)
    rw [add_zero]
    exact ha
  exact ha'.comp 0 hf

/-- I.7 (c2)（計算・軽）：t ↦ a(c + (q + t)²) · (P + δ t) の t = 0 での微分は 2q a′ P + a(c + q²) δ。
    `dA` の係数 (2p_j a′)(p × e_i)_l + a (e_j × e_i)_l の形。仮定：a は c + q² で微分可能 -/
theorem a_times_linear_deriv (a : ℝ → ℝ) (a' c q P δ : ℝ) (ha : HasDerivAt a a' (c + q ^ 2)) :
    HasDerivAt (fun t => a (c + (q + t) ^ 2) * (P + δ * t))
      (2 * q * a' * P + a (c + q ^ 2) * δ) 0 := by
  have hl : HasDerivAt (fun t : ℝ => P + δ * t) δ 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul δ).const_add P
    exact this.congr_deriv (by ring1)
  have h := (a_comp_deriv a a' c q ha).mul hl
  refine h.congr_deriv ?_
  show a' * (2 * q) * (P + δ * 0) + a (c + (q + 0) ^ 2) * δ = 2 * q * a' * P + a (c + q ^ 2) * δ
  simp only [add_zero, mul_zero]
  ring1

/-- I.7 (c3)（系・軽）：Berry 接続の a(s) = 1/(2E(E + m))、E = √(m² + s) について (c2) を当てはめた形。
    a′ は `CFT.AlphaI_AW.berry_deriv` の値 −(2E + m)/(4E³(E + m)²)。仮定：m > 0、m² + c + q² > 0 -/
theorem berry_a_times_linear_deriv (m c q P δ : ℝ) (hm : 0 < m) (hs : 0 < m ^ 2 + (c + q ^ 2)) :
    HasDerivAt
      (fun t => 1 / (2 * Real.sqrt (m ^ 2 + (c + (q + t) ^ 2))
        * (Real.sqrt (m ^ 2 + (c + (q + t) ^ 2)) + m)) * (P + δ * t))
      (2 * q * (-(2 * Real.sqrt (m ^ 2 + (c + q ^ 2)) + m) /
          (4 * Real.sqrt (m ^ 2 + (c + q ^ 2)) ^ 3 * (Real.sqrt (m ^ 2 + (c + q ^ 2)) + m) ^ 2)) * P
        + 1 / (2 * Real.sqrt (m ^ 2 + (c + q ^ 2)) * (Real.sqrt (m ^ 2 + (c + q ^ 2)) + m)) * δ) 0 :=
  a_times_linear_deriv (fun s => 1 / (2 * Real.sqrt (m ^ 2 + s) * (Real.sqrt (m ^ 2 + s) + m))) _ c q P δ
    (CFT.AlphaI_AW.berry_deriv m (c + q ^ 2) hm hs)

end CFT.BerryChain
