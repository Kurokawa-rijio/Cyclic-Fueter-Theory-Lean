/-
  I.7 の小命題 (b)：BPS 方程式 `CFT.AlphaCompleteC2.bps` で使う Φ の微分 dΦ（`dPhi`）が、
  実際の偏微分であることの 1 変数の核。

  Φ = (−i/2)(p/E)·σ、E = √(m² + |p|²)。p_k 方向の切り口 t ↦ p + t e_k で、c = m² + Σ_{j≠k} p_j² とおくと
  E(t) = √(c + (p_k + t)²)。示すこと：
    (b1) d/dt (1/E) = −p_k/E³（j ≠ k の係数 p_j/E の微分は p_j·(−p_k/E³)）
    (b2) d/dt ((p_k + t)/E) = 1/E − p_k²/E³
  これは `dPhi` の係数 (−i/2)(δ_jk/E − p_j p_k/E³) と一致する（行列の形への組立ては小命題 (b3)）。
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace CFT.BPSDeriv

/-- I.7 (b1)（計算・軽）：t ↦ 1/√(c + (q + t)²) の t = 0 での微分は −q/E³（E = √(c + q²)）。
    仮定：c > 0 -/
theorem inv_E_deriv (c q : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t => (Real.sqrt (c + (q + t) ^ 2))⁻¹) (-q / Real.sqrt (c + q ^ 2) ^ 3) 0 := by
  have hpos : 0 < c + q ^ 2 := by positivity
  have hs : Real.sqrt (c + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun t : ℝ => c + (q + t) ^ 2) (2 * q) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_add q).pow 2).const_add c
    refine this.congr_deriv ?_
    first | (simp; done) | (norm_num; done) | (norm_num; ring1) | ring1
  have h2 := h1.sqrt (by show c + (q + 0) ^ 2 ≠ 0; rw [add_zero]; exact hpos.ne')
  have h3 := h2.inv (by show Real.sqrt (c + (q + 0) ^ 2) ≠ 0; rw [add_zero]; exact hs)
  refine h3.congr_deriv ?_
  show -(2 * q / (2 * Real.sqrt (c + (q + 0) ^ 2))) / Real.sqrt (c + (q + 0) ^ 2) ^ 2
    = -q / Real.sqrt (c + q ^ 2) ^ 3
  rw [add_zero]
  first | (field_simp; ring1) | (field_simp; done) | ring1

/-- I.7 (b2)（計算・軽）：t ↦ (q + t)/√(c + (q + t)²) の t = 0 での微分は 1/E − q²/E³。仮定：c > 0 -/
theorem p_over_E_deriv (c q : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t => (q + t) * (Real.sqrt (c + (q + t) ^ 2))⁻¹)
      ((Real.sqrt (c + q ^ 2))⁻¹ - q * q / Real.sqrt (c + q ^ 2) ^ 3) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add q).mul (inv_E_deriv c q hc)
  refine h.congr_deriv ?_
  show 1 * (Real.sqrt (c + (q + 0) ^ 2))⁻¹ + (q + 0) * (-q / Real.sqrt (c + q ^ 2) ^ 3)
    = (Real.sqrt (c + q ^ 2))⁻¹ - q * q / Real.sqrt (c + q ^ 2) ^ 3
  rw [add_zero]
  ring1

/-- I.7 (b1′)（計算・軽）：j ≠ k の係数 p_j/E の p_k 方向の微分は −p_j p_k/E³（定数 p_j を掛けたもの）。
    仮定：c > 0 -/
theorem pj_over_E_deriv (c q pj : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t => pj * (Real.sqrt (c + (q + t) ^ 2))⁻¹)
      (-(pj * q) / Real.sqrt (c + q ^ 2) ^ 3) 0 := by
  refine ((inv_E_deriv c q hc).const_mul pj).congr_deriv ?_
  ring1

end CFT.BPSDeriv
